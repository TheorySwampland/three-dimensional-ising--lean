module

public import UniqueCFT.Lattice.Report.ReverseBound
public import UniqueCFT.Lattice.Report.Speed.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Every translated source has a uniform radial bound when the
translation ranges over one prescribed cell. Every finite observable
has such a bound as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le eventually_subset_box)
open scoped Classical

variable {A : Type} [Fintype A] {C : ℝ} {S : Finset Site} {f : (Site → A) → ℝ}
    {n : ℕ} {i : Site}

omit [Fintype A] in
theorem Reads.boxBound_of_bound (w : Weight) (hf : Reads S f)
    (hs : S ⊆ box n) (hc : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    BoxBound w (2*C*w.value^n) f := by
  have hp := w.pos
  have hs' : C ≤ 2*C*w.value^n :=
    (show C ≤ 2*C by linarith).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ w.lo.le))
  refine ⟨by positivity, fun x => (hb x).trans hs', ?_⟩
  intro m x y h
  rcases le_total m n with hu|hu
  · refine (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← two_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.lo.le hu) (by positivity)
  rw [hf x y (fun j hj => h _ (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp (hs hj)).trans hu))),sub_self,abs_zero]
  positivity

theorem Reads.boxBound [Nonempty A] (w : Weight) (hf : Reads S f) :
    ∃ C : ℝ, BoxBound w C f := by
  obtain ⟨n,hn⟩ := (eventually_subset_box S).exists
  obtain ⟨u,hu⟩ := hf.factor
  have h : ∀ x, |f x| ≤ ‖u‖ := by
    intro x
    rw [hu]
    exact norm_le_pi_norm u (S.restrict x)
  exact ⟨_,hf.boxBound_of_bound w hn (norm_nonneg _) h⟩

namespace Radial

def sourceCost (w : Weight) (n : ℕ) : ℝ := 4 * w.cost * w.value^n

theorem sourceCost_pos (w : Weight) (n : ℕ) : 0 < sourceCost w n :=
  mul_pos (mul_pos (by norm_num) w.cost_pos) (pow_pos w.pos _)

theorem source_boxBound (w : Weight) (a : A) (h : Space A) (i : Site)
    (hi : i ∈ box n) : BoxBound w (sourceCost w n * ‖h‖) (source w a h i) := by
  have hp := w.pos
  have hw := w.cost_pos
  have hm : 4 * (w.cost * ‖h‖) ≤ sourceCost w n * ‖h‖ :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := n) w.lo.le)).trans_eq
      (by unfold sourceCost; ring)
  refine ⟨by have := sourceCost_pos w n; positivity, fun x =>
    (source_bound w a h x i).trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4)
      (by positivity)).trans hm), ?_⟩
  intro m x y hxy
  rcases le_total m n with hu|hu
  · refine (abs_sub _ _).trans ((add_le_add (source_bound w a h x i)
      (source_bound w a h y i)).trans ?_)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.lo.le hu)
      (by positivity)).trans_eq (by unfold sourceCost; ring)
  have hl : localized w a h i (m-n) x = localized w a h i (m-n) y := by
    apply localized_reads
    intro j hj
    apply hxy
    apply mem_box_iff_latticeRadius_le.mpr
    have h₁ := IsingI.Harnack.radius_triangle j i 0
    rw [sub_zero,sub_zero] at h₁
    have := mem_box_iff_latticeRadius_le.mp hi
    have := mem_around.mp hj
    omega
  refine (abs_sub_le _ (localized w a h i (m-n) x) _).trans ?_
  rw [abs_sub_comm (localized w a h i (m-n) x)]
  have ht := source_truncation w a h y i (m-n)
  rw [← hl] at ht
  refine (add_le_add (source_truncation w a h x i (m-n)) ht).trans_eq ?_
  unfold sourceCost
  rw [inv_pow, inv_pow, show w.value^m = w.value^(m-n)*w.value^n from
    ((pow_add _ _ _).symm.trans (congrArg (w.value ^ ·) (Nat.sub_add_cancel hu))).symm]
  field_simp
  ring

end Radial
namespace Radial.Weight

variable (w : Weight) {M m n : ℕ}

theorem owner_three (hM : 2 ≤ M) (hn : 3*M ≤ n) (m : ℕ) (j : Site) (hj : j ∈ box (3*m)) :
    Response.Block.owner n j ∈ box (m/M + 2) := by
  have h : m < M * (m/M + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h₁ := Nat.mod_lt m (show 0 < M by omega)
    have h₂ := Nat.mod_add_div m M
    omega
  have h₀ : 3*m ≤ n * (m/M + 1) := by
    apply (Nat.mul_le_mul_left 3 h.le).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  exact owner_box (k := m/M + 1) (by omega) (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hj).trans h₀))

theorem reverse_smoothing (hw : w.value^3 * (3/4) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {s : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
      {t : ℝ}, W.Follows V hn t → ∀ a : P.menu.A, ∀ {f : (Site → P.menu.A) → ℝ},
        BoxUnit w f → Projection.Decay (w.value⁻¹^3) C (W.reverse hn t V.slot a f) := by
  let v : Weight := ⟨w.value^3,one_lt_pow₀ w.lo (by decide),hw⟩
  obtain ⟨M,hM,hv⟩ := v.choose_block
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((v.weighted_limit hM hv).eventually_le_const
    zero_lt_one).and (eventually_ge_atTop 16))
  have hp := v.pos
  have hu : 1 ≤ v.value^(N+1) := one_le_pow₀ v.lo.le
  have he : w.value⁻¹^3 = v.value⁻¹ := inv_pow _ _
  refine ⟨3*v.value^(N+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3*M)] with n hn' ν p P s W V hn t h a f hf
  have hb (x) : |W.reverse hn t V.slot a f x| ≤ 1 :=
    le_of_tendsto ((h.reverse_limit a hf x).abs)
      (.of_forall fun _ => Law.abs_mean_bound _ fun _ => hf.size _)
  rw [he]
  refine ⟨inv_pos.mpr hp,v.decay,by positivity,fun x => (hb x).trans (by linarith),
    fun m x y hxy => ?_⟩
  rcases le_total m N with hle|hle
  · refine (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ v.lo.le (Nat.succ_le_succ hle))
      (by positivity) (by norm_num)
  obtain ⟨hbound,hm⟩ := hN m hle
  have hk : m/M + 2 ≤ m := by have := cutoff hM hm; omega
  have hg : Reach.budget (m/M+3) (box m) (box m) ≤ v.value⁻¹^m := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm _ (v.value^m)]
    exact hbound
  have hl : w.value⁻¹^(3*m) = v.value⁻¹^m := by rw [pow_mul,he]
  refine le_of_tendsto (((h.reverse_limit a hf x).sub (h.reverse_limit a hf y)).abs)
    ((eventually_ge_atTop m).mono fun j hj => ?_)
  refine (h.middle a hf hk (owner_three hM hn' m) hxy hj hj).trans ?_
  rw [hl]
  calc
    _ ≤ 3*v.value⁻¹^m := by linarith only [hg]
    _ = 3*v.value * v.value⁻¹^(m+1) := by
      rw [pow_succ, mul_mul_mul_comm, mul_inv_cancel₀ hp.ne', mul_one]
    _ ≤ _ := by
      have hv' : v.value ≤ v.value^(N+1) := by
        simpa only [pow_one] using pow_le_pow_right₀ v.lo.le (Nat.le_add_left 1 N)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (by norm_num))
        (by positivity)

end Radial.Weight
end UniqueCFT.Report
end
