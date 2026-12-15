package bean

import (
	"flag"
	"os"
	"strconv"
	"strings"
	"testing"
)

func checkValues(t *testing.T, state State, fields []string, values, context string) {
	t.Helper()
	expected := strings.Fields(values)
	for i, field := range fields {
		want, err := strconv.ParseInt(expected[i], 10, 32)
		got, ok := state.Value(field)
		if err != nil || !ok || got != int32(want) {
			t.Fatalf("%s: %s = (%d, %t), want %d", context, field, got, ok, want)
		}
	}
	if _, ok := state.Value("constructor"); ok {
		t.Fatalf("%s: unknown field found", context)
	}
}

func TestGraph(t *testing.T) {
	source, err := os.ReadFile(flag.Arg(0))
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSuffix(string(source), "\n"), "\n")
	fields := strings.Split(lines[0], "|")
	var actions []string
	if lines[1] != "" {
		actions = strings.Split(lines[1], "|")
	}
	actions = append(actions, "constructor")
	values := make(map[string]string)
	for _, line := range lines[2:] {
		row := strings.Split(line, "|")
		if len(row) != 3 || len(strings.Fields(row[1])) != len(fields) || len(strings.Fields(row[2]))+1 != len(actions) {
			t.Fatalf("invalid row: %s", line)
		}
		values[strings.TrimSpace(row[0])] = row[1]
	}
	reached := map[string]State{"start": Start()}
	for _, line := range lines[2:] {
		row := strings.Split(line, "|")
		name := strings.TrimSpace(row[0])
		state, ok := reached[name]
		if !ok {
			t.Fatalf("state %s was not reached", name)
		}
		checkValues(t, state, fields, row[1], name)
		for i, destination := range append(strings.Fields(row[2]), "-") {
			action := actions[i]
			t.Run(name+"/"+action, func(t *testing.T) {
				next, ok := state.Step(action)
				if ok != (destination != "-") {
					t.Fatalf("step available = %t, expected destination %q", ok, destination)
				}
				if ok {
					checkValues(t, next, fields, values[destination], destination)
					if _, seen := reached[destination]; !seen {
						reached[destination] = next
					}
				}
				checkValues(t, state, fields, row[1], name)
			})
		}
	}
}
