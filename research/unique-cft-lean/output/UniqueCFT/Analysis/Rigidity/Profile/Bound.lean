module

public import UniqueCFT.Analysis.Rigidity.Profile.Axis
public import UniqueCFT.Analysis.Rigidity.Profile.Remote
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derivative bound with a single polynomial growth exponent,
independent of the derivative order. The location and the distance to
the nearest collision may vary with the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V} {L : ℝ} {x : Point ι}

omit [DecidableEq ι] in
theorem cell_power (b n m : ℕ) (x : Point ι) :
    cell b n ((b:ℝ)^m • x) = cell b (n+m) x := by
  funext i
  simp only [cell,Pi.smul_apply,smul_eq_mul,pow_add,mul_assoc]

theorem row_power (b n m : ℕ) (C : V ≃L[ℝ] V) (f : Grid ι → V) (l : List ι)
    (z : Grid ι) :
    row b (normalized C f) l (n+m) z = ((b:ℝ)^m)^l.length •
      (C.symm.toContinuousLinearMap^m) (row b (normalized C f) l n z) := by
  have hu (k : ℕ) : row b (normalized C f) l k z =
      ((b:ℝ)^l.length)^k • (C.symm.toContinuousLinearMap^k) (diff l f z) :=
    congrArg (fun v => ((b:ℝ)^l.length)^k • v) (normalized_mixed C f l k z)
  rw [hu,hu,Nat.add_comm n m,pow_add,pow_add,mul_apply_eq_comp,map_smul,mul_smul,
    ←pow_mul,Nat.mul_comm l.length m,pow_mul]

variable [Fintype ι] [CompleteSpace V]

theorem Scheme.field_power (h : Scheme b δ C f) (hx : x ∈ δ.region) (m : ℕ) (l : List ι) :
    field b (normalized C f) l x = ((b:ℝ)^m)^l.length •
      (C.symm.toContinuousLinearMap^m) (field b (normalized C f) l ((b:ℝ)^m • x)) := by
  have hx' : (b:ℝ)^m • x ∈ δ.region := by
    change 0 < δ.val _
    rw [δ.scale _ (pow_pos (base_pos h.base) m)]
    exact mul_pos (pow_pos (base_pos h.base) m) hx
  have hl := (h.regular.tendsto hx l).comp (tendsto_add_atTop_nat m)
  have hu := (((C.symm.toContinuousLinearMap^m).continuous.tendsto _).comp
    (h.regular.tendsto hx' l)).const_smul (((b:ℝ)^m)^l.length)
  refine tendsto_nhds_unique_of_eventuallyEq hl hu (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,read,cell_power,row_power b n m]

theorem Scheme.axis_bound (h : Scheme b δ C f) (hs : Stable δ L) :
    ∃ Q : ℕ, ∀ (p : ℕ) (i : ι), ∃ K : ℝ, 0 ≤ K ∧ ∀ n (x : Point ι),
      1 ≤ (b:ℝ)^n*δ.val x →
      ‖iteratedDeriv p (fun t : ℝ => kernel b C f (x+t • Pi.single i 1)) 0‖ ≤
        K*((b:ℝ)^n)^Q*size x^Q/(δ.val x)^p := by
  obtain ⟨Q,hQ⟩ := h.remote_bound hs
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt ‖C.symm.toContinuousLinearMap‖ (base_one h.base)
  refine ⟨Q+d,fun p i => ?_⟩
  obtain ⟨K,hK,hk⟩ := hQ p i
  refine ⟨K,hK,fun n x hx => ?_⟩
  let H := (b:ℝ)^n
  have hh : 1 ≤ H := one_le_pow₀ (base_one h.base).le
  have hp : 0 < H := zero_lt_one.trans_le hh
  have hx' : 0 < δ.val x := pos_of_mul_pos_right (zero_lt_one.trans_le hx) hp.le
  have h₁ : ‖C.symm.toContinuousLinearMap‖^n ≤ H^d := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hd.le n).trans_eq
    unfold H
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have h₂ : 1 ≤ δ.val (H • x) := by rw [δ.scale _ hp]; exact hx
  have h₃ := hk _ h₂
  rw [δ.scale _ hp] at h₃
  have hz := size_pos x
  have h₄ := h₃.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le (size_scale hh x) _) hK)
    (pow_nonneg (mul_pos hp hx').le p))
  rw [h.axis_iterate hx' p i,h.field_power hx' n,List.length_replicate,
    norm_smul_of_nonneg (pow_nonneg hp.le p)]
  refine (mul_le_mul_of_nonneg_left ((norm_power _ _ _).trans
    (mul_le_mul h₁ h₄ (norm_nonneg _) (by positivity))) (pow_nonneg hp.le p)).trans ?_
  calc
    _ = K*H^(Q+d)*size x^Q/(δ.val x)^p := by
      rw [mul_pow,mul_pow,pow_add]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_add_right Q d))
          (by positivity)) (pow_nonneg hx'.le _)

end UniqueCFT.Rigidity.Profile
end
