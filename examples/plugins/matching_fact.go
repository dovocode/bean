// Build with go build -buildmode=c-shared -o target/matching_fact.so matching_fact.go.
package main

// #include <stddef.h>
import "C"

import (
	"strings"
	"unsafe"
)

func suggest(goal string) string {
	facts, target, found := strings.Cut(strings.TrimSpace(goal), "\n⊢ ")
	if !found {
		return ""
	}
	for _, line := range strings.Split(facts, "\n") {
		name, kind, ok := strings.Cut(strings.TrimSpace(line), " : ")
		if ok && kind == target {
			return "use " + name
		}
	}
	return ""
}

//export bean_prove_v1
func bean_prove_v1(goal *C.char, length C.size_t, reply *C.char, capacity C.size_t) C.ptrdiff_t {
	request := unsafe.Slice((*byte)(unsafe.Pointer(goal)), length)
	steps := suggest(string(request))
	if C.size_t(len(steps)) > capacity {
		return -1
	}
	buffer := unsafe.Slice((*byte)(unsafe.Pointer(reply)), capacity)
	return C.ptrdiff_t(copy(buffer, steps))
}

func main() {}
