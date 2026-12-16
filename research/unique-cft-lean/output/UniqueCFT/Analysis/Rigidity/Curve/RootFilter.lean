module

public import UniqueCFT.Analysis.Rigidity.Curve.AnalyticPoly
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The three signed moments isolate a prescribed sign, including
zero. Iterating on the finite set of conditions gives weighted counts
on the distinct real roots, with no assumption on multiplicities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial Finset SignType
open scoped Classical

def isolate : SignType → ℝ → ℝ → ℝ → ℝ
  | .zero, a, _, c => a-c
  | .neg, _, b, c => 2⁻¹*(c-b)
  | .pos, _, b, c => 2⁻¹*(c+b)

theorem isolate_indicator (k t : SignType) (a : ℝ) :
    (if t = k then a else 0) = isolate k a (a*t) (a*t*t) := by
  cases k <;> cases t <;> simp only [isolate] <;> norm_num <;> ring

theorem isolate_sum {X : Type*} (s : Finset X) (k : SignType) (t : X → SignType)
    (a : X → ℝ) :
    (∑ x ∈ s, if t x = k then a x else 0) =
      isolate k (∑ x ∈ s, a x) (∑ x ∈ s, a x*t x) (∑ x ∈ s, a x*t x*t x) := by
  simp_rw [isolate_indicator]
  cases k <;> simp only [isolate,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]

variable {ι : Type*}

def selected (p : ℝ[X]) (q : ι → ℝ[X]) (k : ι → SignType) (s : Finset ι) :=
  p.roots.toFinset.filter fun x => ∀ i ∈ s, sign ((q i).eval x) = k i

def query (p : ℝ[X]) (q : ι → ℝ[X]) (k : ι → SignType) (s : Finset ι) (w : ℝ[X]) :=
  ∑ x ∈ selected p q k s, (sign (w.eval x) : ℝ)

theorem query_empty (p : ℝ[X]) (q : ι → ℝ[X]) (k : ι → SignType) (w : ℝ[X]) :
    query p q k ∅ w = ∑ x ∈ p.roots.toFinset, (sign (w.eval x) : ℝ) := by
  simp [query,selected]

theorem query_insert (p : ℝ[X]) (q : ι → ℝ[X]) (k : ι → SignType)
    (s : Finset ι) (i : ι) (w : ℝ[X]) :
    query p q k (insert i s) w = isolate (k i)
      (query p q k s w) (query p q k s (w*q i)) (query p q k s (w*q i*q i)) := by
  have ht : selected p q k (insert i s) =
      (selected p q k s).filter (fun x => sign ((q i).eval x) = k i) := by
    ext x
    simp only [selected,mem_filter,forall_mem_insert]
    constructor
    · exact fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩
    exact fun h => ⟨h.1.1,h.2,h.1.2⟩
  rw [query,ht,sum_filter]
  simpa only [query,eval_mul,sign_mul,SignType.coe_mul] using isolate_sum (selected p q k s)
    (k i) (fun x => sign ((q i).eval x)) (fun x => (sign (w.eval x) : ℝ))

theorem query_pos [Fintype ι] (p : ℝ[X]) (q : ι → ℝ[X]) (k : ι → SignType) :
    0 < query p q k univ 1 ↔ ∃ x ∈ p.roots.toFinset, ∀ i, sign ((q i).eval x) = k i := by
  simp only [query,eval_one,sign_one,SignType.coe_one,sum_const,nsmul_eq_mul,mul_one,Nat.cast_pos,
    card_pos,Finset.Nonempty,selected,mem_filter,mem_univ,forall_true_left]

end UniqueCFT.Rigidity.Curve
end
