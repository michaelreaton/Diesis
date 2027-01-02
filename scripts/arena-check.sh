#!/usr/bin/env bash
# What the Arena runs for each test. Every file goes the same way: one program, one kernel, one command.
# The script never looks at how long a file is. Two things choose between builds of the same source:
# the first line of the file says by which Lean version's rules it has to be checked, and the processor
# says whether the native code can run on it.
set -euo pipefail
# The Arena reads exit code 1 as a rejection. Only the checker may say that, and whatever goes wrong here ends with 70.
trap 'exit 70' ERR EXIT
bin=${DIESIS_ARENA_BIN:-arena-bin}
file=${1:-${IN:?pass an export path or set IN}}
# The header is the first line, and it is read as JSON: the order of the members, blanks,
# and whatever else stands in it do not matter. This only chooses the build. The checker reads the header
# again itself, and declines a file that is not for its rules. So what cannot be read here, or comes after
# 65,536 characters, gets the build with the newest rules and its answer.
header='' format='' lean='' path='' key='' text=''
IFS= read -r -n 65536 header < "$file" || true
# Between two quotes stands a text, and outside of them what gives the header its shape. No file name is meant by any of it.
set -f
IFS='"'
parts=($header)
unset IFS
set +f
for ((i = 0; i < ${#parts[@]}; i++)); do
    shape=${parts[i]}
    for ((at = 0; at < ${#shape}; at++)); do
        case ${shape:at:1} in
            '{' | '[') path+=/$key key='' ;;
            '}' | ']') path=${path%/*} key='' ;;
            :) key=${text//\//?} ;; # the path has its own slashes, and no name that is looked for has a question mark
            ,) key='' ;;
        esac
    done
    if ((++i >= ${#parts[@]})); then break; fi
    text=${parts[i]}
    # A quote after an odd number of backslashes belongs to the text.
    while slashes=${text##*[!\\]}; ((${#slashes} % 2 && i + 1 < ${#parts[@]})); do text+='"'${parts[++i]}; done
    # "met\u0061" is the same text as "meta". Written in this way, what is looked for has at most 42 characters.
    if [[ $text == *\\* ]] && ((${#text} <= 42)); then
        rest=$text text=''
        while [[ $rest == *\\* ]]; do
            text+=${rest%%\\*}
            rest=${rest#*\\}
            letter='?' length=1
            case $rest in
                [\"\\/]*) letter=${rest:0:1} ;;
                u00[2-7][0-9A-Fa-f]*) length=5; printf -v letter "\\x${rest:3:2}" ;;
                u[0-9A-Fa-f][0-9A-Fa-f][0-9A-Fa-f][0-9A-Fa-f]*) length=5 ;;
            esac
            text+=$letter
            rest=${rest:length}
        done
        text+=$rest
    fi
    case $path/$key in
        //meta/format/version | //format/version) format=$text ;;
        //meta/lean/version | //lean/version) lean=$text ;;
    esac
    # Only for format 3.1 the version of Lean is asked for as well.
    if [[ -n $format && ($format != 3.1.0 || -n $lean) ]]; then break; fi
done
# Lean 4.36 and 4.37 share format 3.1. A file that was converted to 3.2 can still name one of them, and is for the newest rules.
profile=4.38.0-rc1
if [[ $format == 3.1.0 ]]; then
    case $lean in
        4.37.0 | 4.37.1) profile=$lean ;;
        *) profile=4.36.0 ;;
    esac
fi
# The native build is compiled for x86-64-v3. Look before starting it: a processor without these
# instructions, or one that cannot be read, gets the managed build of the same source. A missing
# or failing native checker is an error, never a reason to try the other one.
cpu=
cpuinfo=${DIESIS_ARENA_CPUINFO:-/proc/cpuinfo}
if [[ -r $cpuinfo ]]; then
    while IFS= read -r line; do
        if [[ $line == flags* ]]; then cpu="$line "; break; fi
    done < "$cpuinfo"
fi
set -- "$bin/$profile/native/diesis"
for flag in avx2 bmi1 bmi2 fma movbe abm; do
    if [[ $cpu != *" $flag "* ]]; then
        set -- dotnet "$bin/$profile/diesis.dll"
        break
    fi
done
# One kernel decides every file: the second one would only have the time for small ones.
# Only one checker runs, including on failure.
status=0
"$@" --arena-export "$file" --jobs 8 --second off || status=$?
trap - EXIT
if [[ $status == 75 ]]; then exit 2; fi
exit "$status"
