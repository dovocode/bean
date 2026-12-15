def prove(goal):
    lines = goal.splitlines()
    target = lines.pop().removeprefix("⊢ ")
    for line in lines:
        name, _, fact = line.strip().partition(" : ")
        if fact == target:
            return [f"use {name}"]
    return []
