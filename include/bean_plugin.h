#ifndef BEAN_PLUGIN_H
#define BEAN_PLUGIN_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Both buffers belong to Bean and are valid only during this call.
   Read goal_len bytes of UTF-8. Write at most capacity bytes of UTF-8,
   one proof step per line. Neither buffer requires a trailing NUL.
   Return bytes written, 0 for no suggestion, or a negative error code.
   Reserve stdout for Bean. Send diagnostics to stderr. */
#ifdef _WIN32
__declspec(dllexport)
#endif
ptrdiff_t bean_prove_v1(const char *goal, size_t goal_len,
                        char *reply, size_t capacity);

/* For --plugin-entry NAME=SYMBOL:callback, export a function matching
   bean_callback_plugin. The writer uses the host C convention. Call it
   serially with the original context and readable bytes. Do not retain
   pointers after returning. Separate steps with newlines. A nonzero
   return from either function invalidates the entire reply. */
typedef int32_t (*bean_write_chunk)(void *context, const char *data, size_t len);
typedef int32_t (*bean_callback_plugin)(const char *goal, size_t goal_len,
                                        bean_write_chunk write, void *context);

#ifdef __cplusplus
}
#endif
#endif
