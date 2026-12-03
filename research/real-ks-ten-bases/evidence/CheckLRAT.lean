import Std.Tactic.BVDecide.LRAT

open Std.Sat
open Std.Tactic.BVDecide.LRAT

private def readBlock (data : Array String) (width : Nat) : Except String (CNF Nat) := do
  let mut result := #[]
  for line in data do
    let mut lits : Array Int := #[]
    for s in (line.splitOn " ").toArray do
      match s.toInt? with
      | some x => lits := lits.push x
      | none => throw "bad DIMACS integer"
    if lits[lits.size - 1]? != some 0 then throw "missing end of DIMACS clause"
    let mut clause := #[]
    for l in lits.pop do
      if l == 0 || l.natAbs > width then throw "DIMACS literal out of range"
      clause := clause.push (l.natAbs - 1, decide (l > 0))
    result := result.push clause.toList
  return result.toList

private def readRange (data : Array String) (width : Nat) (lo hi : Nat) :
    Nat → Except String (CNF Nat)
  | 0 => throw "DIMACS input exceeded parser depth"
  | fuel + 1 =>
      if hi - lo ≤ 32 then readBlock (data.extract lo hi) width
      else do
        let mid := (lo + hi) / 2
        let left ← readRange data width lo mid fuel
        let right ← readRange data width mid hi fuel
        return left ++ right

private def readCNF (source : String) : Except String (CNF Nat) := do
  let rows := (source.splitOn "\n").filter (· != "")
  let header :: data := rows | throw "empty DIMACS file"
  let ["p", "cnf", variables, clauses] := header.splitOn " " | throw "bad DIMACS header"
  let some width := variables.toNat? | throw "bad variable count"
  let some size := clauses.toNat? | throw "bad clause count"
  if data.length != size then throw "clause count disagrees with the DIMACS header"
  readRange data.toArray width 0 size 32

def main (args : List String) : IO UInt32 := do
  let (formula, certificate, prefixOnly) ←
    match args with
    | [f, c] => pure (f, c, false)
    | [f, c, "prefix"] => pure (f, c, true)
    | _ => throw <| IO.userError "need CNF and LRAT paths, optionally followed by prefix"
  let bytes ← IO.FS.readFile ⟨formula⟩
  let cnf ← IO.ofExcept (readCNF bytes)
  let fullProof ← loadLRATProof ⟨certificate⟩
  let proof := if prefixOnly then fullProof.extract 0 1024 else fullProof
  if check proof cnf then
    IO.println s!"Accepted LRAT with {cnf.length} clauses and {proof.size} proof actions."
    return 0
  IO.println "LRAT was rejected."
  return 1
