// Keep the size probe cheap even on hosts where stat(1) has a large
// startup cost. Only choose how the checker was compiled. Both binaries
// validate their own inputs and run the same kernel with the same limits.
#include <sys/stat.h>

int main(int argc, char **argv)
{
    struct stat info;
    if (argc != 2 || stat(argv[1], &info) || !S_ISREG(info.st_mode))
        return 1;

    // Very short files can have expensive reductions with little parsing.
    // Longer runs amortize JIT startup. Leave both on the managed path.
    return info.st_size >= 1024 * 1024 && info.st_size < 16 * 1024 * 1024 ? 0 : 1;
}
