module

public import StressTensor.IsingIII.StarCore.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Topology.Sequences

/-! A single list of local magnetic words and complex coefficients
parametrizes both vacuum vectors. The real span of word pairs consists
exactly of these evaluations, so its closure is described by one common
sequence for the polynomial and its adjoint. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D
open scoped ComplexConjugate Topology

/-- A finite magnetic polynomial acting on the vacuum. -/
def eval (R : WightmanFamily 2) (P : List (ℂ × List RealTest)) : GNS.space R :=
  (P.map fun a => a.1 • GNS.vector R a.2).sum

/-- Its adjoint conjugates coefficients and reverses every word. -/
def evalStar (R : WightmanFamily 2) (P : List (ℂ × List RealTest)) : GNS.space R :=
  (P.map fun a => conj a.1 • GNS.vector R a.2.reverse).sum

variable {O : Set (Point 2)}

/-- Finite sums of local word pairs belong to the algebraic real span. -/
theorem eval_pair_mem (R : WightmanFamily 2) {P : List (ℂ × List RealTest)}
    (hP : ∀ a ∈ P, FieldIdentity.LocalWord O a.2) :
    (eval R P, evalStar R P) ∈ pairSpan R O := by
  induction P with
  | nil =>
    change (0 : GNS.space R × GNS.space R) ∈ pairSpan R O
    exact (pairSpan R O).zero_mem
  | cons a P ih =>
    have hh := pair_mem R (hP a (List.mem_cons_self ..)) a.1
    have ht := ih (fun z hz => hP z (List.mem_cons.mpr (.inr hz)))
    simp only [eval, evalStar, List.map_cons, List.sum_cons]
    exact (pairSpan R O).add_mem hh ht

variable {R : WightmanFamily 2}

/-- Real multiples can be absorbed into the complex coefficients without
changing the conjugation rule on the second coordinate. -/
theorem mem_pairSpan_iff {q : GNS.space R × GNS.space R} :
    q ∈ pairSpan R O ↔ ∃ P : List (ℂ × List RealTest),
      (∀ a ∈ P, FieldIdentity.LocalWord O a.2) ∧ (eval R P, evalStar R P) = q := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨c, u, hu, rfl⟩ := hq
      refine ⟨[(c, u)], ?_, ?_⟩
      · simpa using hu
      · simp [eval, evalStar]
    | zero =>
      exact ⟨[], by simp, rfl⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨P, hP, rfl⟩ := ihx
      obtain ⟨Q, hQ, rfl⟩ := ihy
      refine ⟨P ++ Q, ?_, ?_⟩
      · intro a ha
        exact (List.mem_append.mp ha).elim (hP a) (hQ a)
      · apply Prod.ext
        · change eval R (P ++ Q) = eval R P + eval R Q
          simp only [eval, List.map_append, List.sum_append]
        · change evalStar R (P ++ Q) = evalStar R P + evalStar R Q
          simp only [evalStar, List.map_append, List.sum_append]
    | smul r x _ ih =>
      obtain ⟨P, hP, rfl⟩ := ih
      let scale (a : ℂ × List RealTest) := ((r : ℂ) * a.1, a.2)
      refine ⟨P.map scale, ?_, ?_⟩
      · intro a ha
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
        exact hP z hz
      · apply Prod.ext
        · change eval R (P.map scale) = r • eval R P
          simp only [eval, scale, List.smul_sum, List.map_map, Function.comp_def,
            mul_smul, Complex.coe_smul]
        · change evalStar R (P.map scale) = r • evalStar R P
          simp only [evalStar, scale, List.smul_sum, List.map_map, Function.comp_def,
            map_mul, Complex.conj_ofReal, mul_smul, Complex.coe_smul]
  · rintro ⟨P, hP, rfl⟩
    exact eval_pair_mem R hP

variable {x y : GNS.space R}

/-- Choose the two approximants from the same polynomial at each step. -/
theorem sequence_of_mem (hxy : (x, y) ∈ (pairSpan R O).topologicalClosure) :
    ∃ P : ℕ → List (ℂ × List RealTest),
      (∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord O a.2) ∧
      Tendsto (fun n => eval R (P n)) atTop (𝓝 x) ∧
      Tendsto (fun n => evalStar R (P n)) atTop (𝓝 y) := by
  change (x, y) ∈ closure (pairSpan R O : Set (GNS.space R × GNS.space R)) at hxy
  obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp hxy
  choose P hP he using fun n => (mem_pairSpan_iff (R := R) (O := O) (q := q n)).mp (hq n)
  have hlim : Tendsto (fun n => (eval R (P n), evalStar R (P n))) atTop (𝓝 (x, y)) :=
    ht.congr fun n => (he n).symm
  exact ⟨P, hP, hlim.fst_nhds, hlim.snd_nhds⟩

/-- A common sequence of local polynomials suffices for closure membership. -/
theorem mem_of_sequence (P : ℕ → List (ℂ × List RealTest))
    (hP : ∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord O a.2)
    (hx : Tendsto (fun n => eval R (P n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => evalStar R (P n)) atTop (𝓝 y)) :
    (x, y) ∈ (pairSpan R O).topologicalClosure := by
  change (x, y) ∈ closure (pairSpan R O : Set (GNS.space R × GNS.space R))
  exact mem_closure_iff_seq_limit.mpr ⟨fun n => (eval R (P n), evalStar R (P n)),
    fun n => eval_pair_mem R (hP n), hx.prodMk_nhds hy⟩

theorem mem_iff_sequence :
    (x, y) ∈ (pairSpan R O).topologicalClosure ↔
      ∃ P : ℕ → List (ℂ × List RealTest),
        (∀ n, ∀ a ∈ P n, FieldIdentity.LocalWord O a.2) ∧
        Tendsto (fun n => eval R (P n)) atTop (𝓝 x) ∧
        Tendsto (fun n => evalStar R (P n)) atTop (𝓝 y) := by
  exact ⟨sequence_of_mem, fun ⟨P, hP, hx, hy⟩ => mem_of_sequence P hP hx hy⟩

end StressTensor.IsingIII.StarCore
end
