#!/usr/bin/env python3
"""Prepare or check the version and commit in Arena's checkers/diesis.yaml."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

import yaml  # From the Arena environment.

ROOT = Path(__file__).resolve().parents[1]
URL = "https://github.com/michaelreaton/Diesis"


def release(revision, version):
    rev = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", revision + "^{commit}"],
        cwd=ROOT, text=True).strip()
    project = subprocess.check_output(
        ["git", "show", rev + ":src/Diesis.Cli/Diesis.Cli.csproj"], cwd=ROOT)
    versions = ET.fromstring(project).findall("PropertyGroup/Version")
    if len(versions) != 1 or versions[0].text != version or not version.strip():
        raise ValueError(f"Expected Diesis {version} but {rev} declares {[v.text for v in versions]}")
    return rev


def declaration(text):
    root = yaml.compose(text, Loader=yaml.SafeLoader)
    if not isinstance(root, yaml.MappingNode):
        raise ValueError("Expected a checker declaration")
    keys = [key.value for key, _ in root.value]
    if len(set(keys)) != len(keys) or "<<" in keys:
        raise ValueError("Duplicate or merged checker fields")
    data = yaml.safe_load(text)
    if data.get("url") != URL or not re.fullmatch("[0-9a-f]{40}", str(data.get("rev"))):
        raise ValueError("Expected a pinned Diesis declaration")
    return data


def check(text, rev, version):
    data = declaration(text)
    if data.get("version") != version or not version.strip():
        raise ValueError(f"Missing or incorrect top-level Diesis version, expected {version!r}")
    if data["rev"] != rev:
        raise ValueError("Wrong Diesis revision")
    return data


def update_profiles(text):
    """Migrate only the known Arena publish loop. Leave custom build logic for review."""
    data = declaration(text)
    old_loop = 'for profile in 4.36.0 4.38.0-rc1; do'
    loop = 'for profile in 4.36.0 4.37.0 4.37.1 4.38.0-rc1; do'
    old_description = 'It selects the Lean 4.38.0-rc1 or 4.36.0 kernel from the export format'
    description = 'It selects the Lean kernel from the export format and Lean version'
    build = data.get('build', '')
    if [line.strip() for line in build.splitlines() if line.strip().startswith('for profile in ')] not in (
            [old_loop], [loop]):
        raise ValueError('Review the Arena build. Expected one recognized profile loop')
    expected = dict(data, build=build.replace(old_loop, loop))
    if 'description' in data:
        expected['description'] = data['description'].replace(old_description, description)
    updated = text.replace(old_loop, loop).replace(old_description, description)
    if declaration(updated) != expected:
        raise ValueError('Unexpected changes outside the profile loop and description')
    return updated


def prepare(text, rev, version):
    old = declaration(text)
    previous = old["rev"]
    # Preserve the Arena-owned build, run commands, comments and formatting.
    text = re.sub(r"^version:.*\n?", "", text, flags=re.M)
    text, n = re.subn(r"^rev:.*$", lambda _: f'version: {json.dumps(version)}\nrev: "{rev}"',
                      text, flags=re.M)
    if n != 1:
        raise ValueError("Expected one top-level rev line")
    old_link = f"{URL}/blob/{previous}/"
    new_link = f"{URL}/blob/{rev}/"
    text = text.replace(old_link, new_link)
    expected = dict(old, version=version, rev=rev)
    if "description" in expected:
        expected["description"] = expected["description"].replace(old_link, new_link)
    if check(text, rev, version) != expected:
        raise ValueError("Unexpected changes outside metadata")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("declaration", type=Path)
    parser.add_argument("--revision", required=True, help="Diesis commit to submit")
    parser.add_argument("--version", required=True, help="intended Diesis package version")
    parser.add_argument("--output", type=Path, help="write a new declaration instead of validating")
    parser.add_argument("--update-profiles", action="store_true",
                        help="also migrate or check the Arena publish loop for Lean 4.37")
    args = parser.parse_args()
    try:
        text = args.declaration.read_text()
        rev = release(args.revision, args.version)
        if args.update_profiles:
            updated = update_profiles(text)
            if not args.output and updated != text:
                raise ValueError("Arena declaration still needs the Lean 4.37 profiles")
            text = updated
        if args.output:
            content = prepare(text, rev, args.version)
            with args.output.open("x") as stream:
                stream.write(content)
        else:
            check(text, rev, args.version)
    except (ValueError, OSError, subprocess.CalledProcessError, ET.ParseError, yaml.YAMLError) as error:
        parser.error(str(error))
    print(f"Diesis {args.version} at {rev}")


if __name__ == "__main__":
    main()
