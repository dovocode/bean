-- Read one Bean goal and suggest a local fact with the same type.
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let lines := input.trimAsciiEnd.toString.splitOn "\n"
  let target := (lines.getLast?.getD "").dropPrefix "⊢ "
  for line in lines do
    if let [name, type] := line.trimAscii.toString.splitOn " : " then
      if type == target.toString then
        IO.println s!"use {name}"
        return
  throw <| IO.userError "no matching fact"
