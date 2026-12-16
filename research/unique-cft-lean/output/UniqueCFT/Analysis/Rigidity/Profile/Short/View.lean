module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Estimate
public import UniqueCFT.Analysis.Rigidity.Profile.Bound
public import UniqueCFT.Analysis.Rigidity.Profile.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A linear view of an approaching pair can leave a coordinate fixed,
move a single coordinate forward or move it backward. Each case uses
one of the pure derivative bounds of the same separated kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set
open scoped ContDiff

variable {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ}
    {S : Set (Config ι)} {i : ι} {v : Config (Option ι) → Point κ}
    {C : V ≃L[ℝ] V} {f : Grid κ → V} {δ : Gap κ} {L : ℝ}

def View (v : Config (Option ι) → Point κ) : Prop :=
  ContDiff ℝ ∞ v ∧ ∀ y j, ∃ k : κ, ∃ c : ℝ, (c = 1 ∨ c = -1 ∨ c = 0) ∧
    ∀ t : ℝ, v (y + t • Pi.single j 1) = v y + (c*t) • Pi.single k 1

def Covered (S : Set (Config ι)) (i : ι) (δ : Gap κ) (v : Config (Option ι) → Point κ) :=
  ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ x ∈ S, ∀ y,
    dist (drop y) x ≤ r → radius i y ≤ r →
      size (v y) ≤ A ∧ radius i y ≤ δ.val (v y)

omit [CompleteSpace V] in
theorem view_norm {F : Point κ → V} (hv : View v) (y : Config (Option ι))
    (j : Option ι × Fin 3) (p : ℕ) :
    ∃ k : κ,
      ‖iteratedDeriv p (fun t : ℝ => F (v (y+t • Pi.single j 1))) 0‖ ≤
      ‖iteratedDeriv p (fun t : ℝ => F (v y+t • Pi.single k 1)) 0‖ := by
  obtain ⟨k,c,hc,he⟩ := hv.2 y j
  refine ⟨k,?_⟩
  simp_rw [he]
  rcases hc with rfl | rfl | rfl
  · simp only [one_mul,le_refl]
  · simp only [neg_one_mul]
    have h := iteratedDeriv_comp_neg p (fun t : ℝ => F (v y+t • Pi.single k 1)) 0
    rw [h]
    simp [norm_smul]
  cases p with
  | zero => simp
  | succ p => simp [iteratedDeriv_const]

theorem View.bounds (hv : View v) (hs : Stable δ L) (hc : Covered S i δ v)
    (h : Scheme b δ C f) : Bounds b S i (fun y => kernel b C f (v y)) := by
  obtain ⟨r,A,hr,hA,hw⟩ := hc
  obtain ⟨Q,hQ⟩ := h.axis_bound hs
  refine ⟨Q,fun p => ?_⟩
  choose K hK hk using hQ p
  let D := ∑ k, K k
  have hd : 0 ≤ D := Finset.sum_nonneg fun k _ => hK k
  refine ⟨r,D*A^Q,hr,by positivity,?_⟩
  intro n x hx y hy hu hn
  obtain ⟨ha,hδ⟩ := hw x hx y hy hu
  have hp : 0 < radius i y := pos_of_mul_pos_right (zero_lt_one.trans_le hn) (by positivity)
  have hz : v y ∈ δ.region := hp.trans_le hδ
  refine ⟨(h.smooth.contDiffAt (δ.region_open.mem_nhds hz)).comp y hv.1.contDiffAt,?_⟩
  intro j
  obtain ⟨k,hv'⟩ := view_norm (F := kernel b C f) hv y j p
  have he := hn.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  have hl : K k ≤ D := Finset.single_le_sum (fun k _ => hK k) (Finset.mem_univ k)
  refine (hv'.trans (hk k n (v y) he)).trans ?_
  rw [show D*A^Q*((b:ℝ)^n)^Q = D*((b:ℝ)^n)^Q*A^Q by ring]
  exact div_le_div₀ (by positivity) (mul_le_mul
    (mul_le_mul_of_nonneg_right hl (by positivity))
    (pow_le_pow_left₀ (size_pos _).le ha _) (pow_nonneg (size_pos _).le _) (by positivity))
    (pow_pos hp p) (pow_le_pow_left₀ hp.le hδ p)

end UniqueCFT.Rigidity.Profile.Short
end
