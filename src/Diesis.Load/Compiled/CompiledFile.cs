// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.IO;
using System.Text;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Load.Compiled;

/// <summary>
/// One file in which Lean has stored a compiled module or a part of it: its header, and its bytes
/// by their place. Only the pages that are asked for are read, and each of them once.
/// </summary>
/// <remarks>
/// The file is an image of Lean's memory. After the header come objects that point to each other
/// by address, as if the file stood in memory at <see cref="BaseAddress"/>. The header says so and
/// everything in it can be wrong. This class answers for the bounds of the file;
/// <see cref="CompiledModule"/> answers for the objects.
/// </remarks>
internal sealed class CompiledFile : IDisposable
{
    private const int PageBits = 12;
    private const int PageBytes = 1 << PageBits;
    private const int VersionAt = 7, VersionBytes = 33, GitHashAt = 40, GitHashBytes = 40, BaseAt = 80;

    private readonly OpenFiles _openFiles;
    private readonly byte[]?[] _pages;
    private SafeFileHandle? _handle;
    private ulong[]? _hashes;
    private bool _disposed;

    private CompiledFile(string path, OpenFiles openFiles, SafeFileHandle handle)
    {
        Path = path;
        Number = openFiles.NextNumber();
        Length = RandomAccess.GetLength(handle);
        _openFiles = openFiles;
        Times = TimesOf(handle);
        _handle = handle;
        _pages = new byte[]?[checked((int)((Length + PageBytes - 1) >> PageBits))];
    }

    public string Path { get; }

    public long Length { get; }

    /// <summary>The number of the file format. Lean 4.33 to 4.36 write 2, Lean 4.37 writes 4 and Lean 4.38 writes 5.</summary>
    public int Format { get; private set; }

    /// <summary>The version of the Lean that wrote the file, for example <c>4.37.1</c>.</summary>
    public string LeanVersion { get; private set; } = "";

    public string LeanGitHash { get; private set; } = "";

    /// <summary>The address that the pointers in the file take its first byte to have.</summary>
    public ulong BaseAddress { get; private set; }

    /// <summary>Where the objects begin.</summary>
    public long ObjectsAt { get; private set; }

    /// <summary>The address of the module's description, as the header states it.</summary>
    public ulong RootAddress { get; private set; }

    /// <summary>When the file was made and last written, asked of the file that is open and not of its path.</summary>
    public (DateTime Made, DateTime Written) Times { get; }

    /// <summary>The place of the file among those of its library, for tables by file.</summary>
    public int Number { get; }

    /// <exception cref="CompiledFileException">It is no compiled module, or of a format this reader does not know.</exception>
    /// <exception cref="IOException">It cannot be read.</exception>
    public static CompiledFile Open(string path, OpenFiles openFiles)
    {
        SafeFileHandle handle = Open(path);
        CompiledFile? file = null;
        try
        {
            file = new CompiledFile(path, openFiles, handle);
            openFiles.Opened(file);
            file.ReadHeader();
            return file;
        }
        catch
        {
            if (file is null) handle.Dispose();
            else file.Dispose();
            throw;
        }
    }

    private static SafeFileHandle Open(string path)
        => File.OpenHandle(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite | FileShare.Delete, FileOptions.RandomAccess);

    private static (DateTime Made, DateTime Written) TimesOf(SafeFileHandle handle) => (File.GetCreationTimeUtc(handle), File.GetLastWriteTimeUtc(handle));

    // The file under this path can be another one by now, for example after a build at the same time.
    private SafeFileHandle Reopen()
    {
        ObjectDisposedException.ThrowIf(_disposed, this);
        SafeFileHandle handle = Open(Path);
        if (RandomAccess.GetLength(handle) != Length || TimesOf(handle) != Times)
        {
            handle.Dispose();
            throw Damaged("it changed while it was read");
        }
        _handle = handle;
        _openFiles.Opened(this);
        return handle;
    }

    private void ReadHeader()
    {
        const int rootInFormat2 = 88, sizeInFormat4 = 88, rootInFormat4 = 96;
        if (Length < rootInFormat2 + 8) throw Damaged("it is too short for a compiled module");
        byte[] header = Bytes(0, rootInFormat2 + 8);
        if (!header.AsSpan(0, 5).SequenceEqual("olean"u8)) throw Damaged("it does not begin as a compiled module of Lean does");
        Format = header[5];
        if (Format is not (2 or 4 or 5))
            throw Damaged($"it has the file format {Format}; this reader knows 2 (Lean 4.33 to 4.36), 4 (Lean 4.37) and 5 (Lean 4.38)");
        // The flag says that big numbers are stored as the GMP library keeps them, which Lean did until 4.37.
        if (header[6] != (Format == 5 ? 0 : 1)) throw Damaged($"its flags are {header[6]}, which no release of Lean writes in the format {Format}");
        LeanVersion = Text(header.AsSpan(VersionAt, VersionBytes), "Lean version");
        LeanGitHash = Text(header.AsSpan(GitHashAt, GitHashBytes), "Lean commit");
        BaseAddress = BinaryPrimitives.ReadUInt64LittleEndian(header.AsSpan(BaseAt));
        if (Format == 2)
        {
            RootAddress = BinaryPrimitives.ReadUInt64LittleEndian(header.AsSpan(rootInFormat2));
            ObjectsAt = rootInFormat2 + 8;
        }
        else
        {
            RootAddress = Word(rootInFormat4);
            ObjectsAt = rootInFormat4 + 8;
            ulong size = BinaryPrimitives.ReadUInt64LittleEndian(header.AsSpan(sizeInFormat4));
            if (size != (ulong)(Length - ObjectsAt))
                throw Damaged($"its header promises {size} bytes of objects and {Length - ObjectsAt} follow");
        }
        if (BaseAddress % 8 != 0 || BaseAddress > ulong.MaxValue - (ulong)Length) throw Damaged("its base address is impossible");
    }

    private string Text(ReadOnlySpan<byte> bytes, string what)
    {
        int end = bytes.IndexOf((byte)0);
        ReadOnlySpan<byte> text = end < 0 ? bytes : bytes[..end];
        if (text.IsEmpty || text.ContainsAnyExceptInRange((byte)' ', (byte)'~') || (end >= 0 && bytes[end..].ContainsAnyExcept((byte)0)))
            throw Damaged($"the {what} in its header is not readable");
        return Encoding.ASCII.GetString(text);
    }

    /// <summary>The word at a place that is a multiple of eight, so that no word lies on two pages.</summary>
    public ulong Word(long at)
    {
        if ((at & 7) != 0 || at < 0 || at > Length - 8) throw Damaged($"byte {at} is no place of a word");
        return BinaryPrimitives.ReadUInt64LittleEndian(Page(at).AsSpan((int)(at & (PageBytes - 1))));
    }

    /// <summary>A copy of some of the bytes.</summary>
    public byte[] Bytes(long at, long count)
    {
        if (at < 0 || count < 0 || at > Length || count > Length - at) throw Damaged($"{count} bytes from byte {at} do not lie in it");
        if (count > Array.MaxLength) throw Damaged($"{count} bytes from byte {at} are too many for one value");
        var bytes = new byte[count];
        for (int done = 0; done < bytes.Length;)
        {
            int from = (int)((at + done) & (PageBytes - 1));
            int take = Math.Min(PageBytes - from, bytes.Length - done);
            Page(at + done).AsSpan(from, take).CopyTo(bytes.AsSpan(done));
            done += take;
        }
        return bytes;
    }

    /// <summary>What Lake would write down for this file. It is of the bytes that this reader sees, whatever happens to the file.</summary>
    /// <remarks>
    /// Only pages that something else asks for stay in memory. The hash up to the end of each page does as well, and a
    /// page that is asked for later has to lead to it again.
    /// </remarks>
    public ulong ContentHash()
    {
        if (_hashes is null)
        {
            var hashes = new ulong[_pages.Length];
            var passing = new byte[PageBytes];
            ulong hash = LeanHash.Begin(Length);
            for (int number = 0; number < hashes.Length; number++)
            {
                byte[]? page = _pages[number];
                if (page is null) Fill(page = passing, number);
                hashes[number] = hash = HashAfter(hash, page, number);
            }
            _hashes = hashes;
        }
        return LeanHash.Mix(LeanHash.Nil, _hashes[^1]);
    }

    private ulong HashAfter(ulong hash, byte[] page, int number) =>
        number < _pages.Length - 1 ? LeanHash.Next(hash, page) : LeanHash.Last(hash, page.AsSpan(0, (int)(Length - ((long)number << PageBits))));

    private byte[] Page(long at) => _pages[at >> PageBits] ?? ReadPage((int)(at >> PageBits));

    private byte[] ReadPage(int number)
    {
        var page = new byte[PageBytes];
        Fill(page, number);
        if (_hashes is not null && HashAfter(number == 0 ? LeanHash.Begin(Length) : _hashes[number - 1], page, number) != _hashes[number])
            throw Damaged("it changed while it was read");
        return _pages[number] = page;
    }

    private void Fill(byte[] page, int number)
    {
        SafeFileHandle handle = _handle ?? Reopen();
        long at = (long)number << PageBits;
        int wanted = (int)Math.Min(PageBytes, Length - at);
        for (int done = 0; done < wanted;)
        {
            int read = RandomAccess.Read(handle, page.AsSpan(done, wanted - done), at + done);
            if (read == 0) throw Damaged("it became shorter while it was read");
            done += read;
        }
    }

    public CompiledFileException Damaged(string reason) => new(Path, reason);

    public bool IsOpen => _handle is not null;

    /// <summary>Gives the file back to the system until something is asked for that was not read yet.</summary>
    public void Close()
    {
        _handle?.Dispose();
        _handle = null;
    }

    public void Dispose()
    {
        _disposed = true;
        Close();
    }
}
