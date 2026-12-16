import Lean.Data.NameMap
import Lean.Util.FoldConsts

/-! Performance diagnostic. Reconstruct the traversal of dependency
names only and compare the depths of the observed left branches.
No proof is replayed here and no result is used for verification. -/

open Lean

structure Info where
  kind : String
  deps : NameSet
  safe : Bool
  deriving Inhabited

abbrev Table := Std.HashMap Name Info

def loadTable (f : String) : IO Table := do
  let h ← IO.FS.Handle.mk f .read
  let mut names := #[Name.anonymous]
  let mut t : Table := {}
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    let cells := ((l.dropEnd 1).toString.splitOn "\t").toArray
    let a := cells[0]!
    let i := (a.drop 1).toString.toNat!
    if a.startsWith "s" then
      names := names.push (Name.str names[i]! cells[1]!)
    else if a.startsWith "n" then
      names := names.push (Name.num names[i]! cells[1]!.toNat!)
    else
      let used (r : String) := if r.isEmpty then [] else
        (r.splitOn " ").map fun k => names[k.toNat!]!
      let set (ns : List Name) := ns.foldl (init := ({} : NameSet)) fun s n => s.insert n
      let ty := set (used cells[2]!)
      let val := used cells[3]!
      let extra := if cells[1]! == "types" || cells[1]! == "recs" then
        NameSet.ofList val else set val
      t := t.insert names[i]! ⟨cells[1]!, ty ++ extra, a.startsWith "d"⟩
  return t

abbrev Tree := Std.DTreeMap.Internal.Impl Name (fun _ => Unit)
def tree (s : NameSet) : Tree := (show Std.TreeSet Name Name.quickCmp from s).inner.inner.inner

structure Search where
  table : Table
  seen : IO.Ref (Std.HashSet Name)
  number : IO.Ref Nat
  best : IO.Ref Nat
  target : List Nat

def diff : List Nat → List Nat → Nat
  | [], [] => 0
  | a::s, b::t => (max a b - min a b) + diff s t
  | _, _ => 1000

partial def locate (s : Search) (tr : Tree) (d : Nat) (parents : List (Nat × Name)) : IO Unit := do
  match tr with
  | .leaf => return
  | .inner _ k _ a b =>
    locate s a (d+1) parents
    let fresh ← s.seen.modifyGet fun v =>
      if v.contains k then (false,v) else (true,v.insert k)
    if fresh then
      if let some info := s.table[k]? then
        let path := (d,k)::parents
        locate s (tree info.deps) 1 path
        let num ← s.number.modifyGet fun n => (n+1, n+1)
        if path.length == s.target.length && info.kind == "thm" then
          let depth := path.reverse.map Prod.fst
          let score := diff depth s.target
          if score ≤ (← s.best.get) then
            s.best.set score
            IO.println s!"match distance {score}, declaration {num}, depth {depth}"
            IO.println (String.intercalate " / " (path.reverse.map (fun p => p.2.toString)))
    locate s b d parents

def main (args : List String) : IO Unit := do
  let file :: ds := args | throw (IO.userError "supply name index and traversal depths")
  let mut t ← loadTable file
  for n in [`Quot.mk, `Quot.lift, `Quot.ind] do t := t.erase n
  let mut keys : NameSet := {}
  for (n,v) in t.toList do
    if v.safe then keys := keys.insert n
  let s : Search := ⟨t,← IO.mkRef {},← IO.mkRef 0,← IO.mkRef 8,ds.map String.toNat!⟩
  IO.println s!"{t.size} entries"
  for n in [`String.ofList, `Char.ofNat] do
    locate s (tree (({} : NameSet).insert n)) 1 []
  locate s (tree keys) 1 []
  IO.println s!"count {← s.number.get}, closest distance {← s.best.get}"
