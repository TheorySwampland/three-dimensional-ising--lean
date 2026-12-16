module

public import UniqueCFT.Analysis.Rigidity.Profile.Weighted
import Mathlib.Tactic.Positivity

/-! The weighted normalized families meet the hypotheses of the
mixed difference theorem. The high order required to start the
descent is independent of the physical location. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter
open scoped Topology

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b Q p h : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V} {L : ℝ}

theorem diff_smul [DecidableEq ι] (l : List ι) (a : ℝ) (f : Grid ι → V) :
    diff l (fun y => a • f y) = fun y => a • diff l f y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext z
    simp only [diff_cons,ih,smul_sub]

variable [Fintype ι]

def family (δ : Gap ι) (C : V ≃L[ℝ] V) (f : Grid ι → V) (Q p : ℕ) :
    Table ι (remote δ) V :=
  fun x n z => weight δ Q p x.val • normalized C f n z

def ratio (b Q h : ℕ) (C : V ≃L[ℝ] V) :=
  ‖C.symm.toContinuousLinearMap‖*(b:ℝ)^Q/(b:ℝ)^h

theorem defect_decay (hb : 2 ≤ b) (hs : Stable δ L) (hp : p ≤ h)
    (hc : Growth δ Q h (drift b C f)) :
    Decay (mesh hb (Subtype.val : remote δ → Point ι)) (ratio b Q h C)
      (defect b (family δ C f Q p)) := by
  let T := C.symm.toContinuousLinearMap
  refine hc.weighted hb hs hp (norm_nonneg T) (norm_nonneg T) fun x n z => ?_
  unfold defect family
  rw [←smul_sub,norm_smul_of_nonneg (weight_pos _ _ _).le,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
  change ‖error b (normalized C f) n z‖ ≤ ‖T‖ * (‖T‖^n * ‖drift b C f z‖)
  rw [normalized_error,←mul_assoc,←pow_succ']
  exact norm_power T _ _

variable [DecidableEq ι] {l : List ι}

theorem mixed_decay (hb : 2 ≤ b) (hs : Stable δ L) (hp : p ≤ h)
    (hc : Growth δ Q h (diff l f)) :
    Decay (mesh hb (Subtype.val : remote δ → Point ι)) (ratio b Q h C)
      (delta l (family δ C f Q p)) := by
  refine hc.weighted hb hs hp zero_le_one (norm_nonneg C.symm.toContinuousLinearMap)
    fun x n z => ?_
  unfold delta family
  rw [diff_smul,norm_smul_of_nonneg (weight_pos _ _ _).le,mul_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
  rw [← show mixed l (normalized C f) n z = diff l (normalized C f n) z from rfl,
    normalized_mixed]
  exact norm_power _ _ _

theorem family_limit [CompleteSpace V] (hb : 2 ≤ b) (hs : Stable δ L) (i : ι)
    (hc : ∀ h, Growth δ Q h (drift b C f))
    (hd : ∀ h j, Growth δ Q h (diff (List.replicate h j) f)) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : remote δ,
      ‖limUnder atTop ((mesh hb (Subtype.val : remote δ → Point ι)).sample
        (List.replicate p i) (family δ C f Q p) x)‖ ≤ K := by
  let D := ‖C.symm.toContinuousLinearMap‖
  have hρ : 0 < rate b p := by have := base_pos hb; unfold rate; positivity
  obtain ⟨k,hk⟩ := order_exists hb hρ D Q
  let r := max k p
  have hr : ratio b Q r C ≤ rate b p :=
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ D*(b:ℝ)^Q)
      (pow_pos (base_pos hb) _) (pow_le_pow_right₀ (base_one hb).le (le_max_left _ _))).trans hk
  have hh : 0 ≤ ratio b Q r C := by unfold ratio; positivity
  have h₀ := (mixed_decay (C := C) hb hs (le_refl p) (hd p i)).initial
  have he := (defect_decay hb hs (le_max_right k p) (hc r)).weaken hh hr
  have hu (j : ι) := (mixed_decay (C := C) hb hs (le_max_right k p) (hd r j)).weaken hh hr
  obtain ⟨K,hK,hlim⟩ := jet_limit (p := r) h₀ (by simpa only [List.length_replicate] using he)
    (by simpa only [List.length_replicate] using hu)
  exact ⟨K,hK,fun x => (hlim x).2.1⟩

end UniqueCFT.Rigidity.Profile
end
