#include "bean_plugin.h"
#include <string.h>

/* Suggest the first local fact whose type exactly matches the goal. */
ptrdiff_t bean_prove_v1(const char *goal, size_t goal_len,
                        char *reply, size_t capacity) {
    const char *end = goal + goal_len;
    if (end == goal || end[-1] != '\n') return -1;
    const char *target = --end;
    while (target > goal && target[-1] != '\n') --target;
    const char marker[] = "⊢ ";
    if ((size_t)(end - target) < sizeof(marker) - 1 ||
        memcmp(target, marker, sizeof(marker) - 1)) return -1;
    const char *type = target + sizeof(marker) - 1;
    size_t type_len = end - type;

    while (goal < target) {
        const char *line_end = memchr(goal, '\n', target - goal);
        if (!line_end) return -1;
        while (goal < line_end && *goal == ' ') ++goal;
        const char *space = memchr(goal, ' ', line_end - goal);
        if (space && (size_t)(line_end - space) == type_len + 3 &&
            !memcmp(space, " : ", 3) && !memcmp(space + 3, type, type_len)) {
            size_t name_len = space - goal;
            if (capacity < 4 + name_len) return -2;
            memcpy(reply, "use ", 4);
            memcpy(reply + 4, goal, name_len);
            return 4 + name_len;
        }
        goal = line_end + 1;
    }
    return 0;
}
