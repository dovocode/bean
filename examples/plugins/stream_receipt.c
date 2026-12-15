#include "bean_plugin.h"
#include <string.h>

/* Suggest a receipt only when the goal asks for proof of payment. */
int32_t stream_receipt(const char *goal, size_t len, bean_write_chunk write, void *context) {
    const char target[] = "⊢ paid\n";
    size_t size = sizeof(target) - 1;
    if (len < size || memcmp(goal + len - size, target, size)) return 0;
    if (write(context, "use ", 4) != 0) return -1;
    return write(context, "receipt", 7);
}
