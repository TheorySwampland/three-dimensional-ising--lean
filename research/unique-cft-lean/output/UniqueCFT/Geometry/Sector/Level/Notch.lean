module

public import UniqueCFT.Geometry.Sector.Level.Pack
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # A continuous minorant flat on a neighborhood of each specified point -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level.OutwardCost

open Wedge Set

variable {H : Profile → ℝ} {c d z a b r η : ℝ}

def notch (c d z r y : ℝ) : ℝ :=
  min d (max c (c + (d-c)*(|y-z|-r)/r))

theorem notch_continuous (c d z r : ℝ) : Continuous (notch c d z r) := by
  unfold notch
  fun_prop

theorem notch_bounds (hcd : c ≤ d) (z r y : ℝ) : notch c d z r y ∈ Icc c d :=
  ⟨le_min hcd (le_max_left _ _),min_le_left _ _⟩

theorem notch_inside (hcd : c ≤ d) (hr : 0 < r) {y : ℝ} (hy : |y-z| ≤ r) :
    notch c d z r y = c := by
  have ht := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcd) (sub_nonpos.mpr hy)) hr.le
  rw [notch, max_eq_left (add_le_of_nonpos_right ht), min_eq_right hcd]

theorem notch_outside (hcd : c ≤ d) (hr : 0 < r) {y : ℝ} (hy : 2*r ≤ |y-z|) :
    notch c d z r y = d := by
  have ht : d-c ≤ (d-c)*(|y-z|-r)/r := by
    rw [le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left (by linarith only [hy]) (sub_nonneg.mpr hcd)
  rw [notch, min_eq_left (le_trans (by linarith only [ht]) (le_max_right _ _))]

theorem one (h : OutwardCost H c d) (hcd : c ≤ d) (hη : 0 < η) (hb : b < z) (ha : z < a) :
    ∃ (r : ℝ) (F : Profile), 0 < r ∧ Continuous F ∧ (∀ y, F y ∈ Icc c d) ∧
      (∀ y, a ≤ y → F y = d) ∧ (∀ y, y ≤ b → F y = d) ∧
      (∀ y, |y-z| ≤ r → F y = c) ∧ H F - H (const d) < η := by
  obtain ⟨ρ,hρ,hs⟩ := h.single hcd hη
  let r := min ρ (min (a-z) (z-b)) / 2
  have hr : 0 < r := half_pos (lt_min hρ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)))
  obtain ⟨h₁,h₂,h₃⟩ : 2*r ≤ ρ ∧ 2*r ≤ a-z ∧ 2*r ≤ z-b := by
    rw [← le_min_iff, ← le_min_iff]
    exact le_of_eq (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))
  refine ⟨r,notch c d z r,hr,notch_continuous _ _ _ _,notch_bounds hcd _ _,
    ?_,?_,fun _ => notch_inside hcd hr,?_⟩
  · exact fun y hy => notch_outside hcd hr
      (le_trans (by linarith only [hy,h₂]) (le_abs_self _))
  · exact fun y hy => notch_outside hcd hr
      (le_trans (by linarith only [hy,h₃]) (neg_le_abs _))
  · exact hs z _ (notch_continuous _ _ _ _) (notch_bounds hcd _ _)
      (fun _ hy => notch_outside hcd hr (h₁.trans hy))

theorem below {Z : Finset ℝ} (hz : ∀ x ∈ Z, x < z) :
    ∃ b : ℝ, b < z ∧ ∀ x ∈ Z, x < b := by
  rcases Z.eq_empty_or_nonempty with rfl | h
  · exact ⟨z-1,sub_lt_self _ one_pos,by simp⟩
  obtain ⟨b,hb,hz⟩ := exists_between (hz _ (Z.max'_mem h))
  exact ⟨b,hz,fun x hx => (Z.le_max' x hx).trans_lt hb⟩

theorem finite (h : OutwardCost H c d) (hcd : c ≤ d)
    (Z : Finset ℝ) (ha : ∀ z ∈ Z, z < a) (hη : 0 < η) :
    ∃ (r : ℝ) (F : Profile), 0 < r ∧ Continuous F ∧ (∀ y, F y ∈ Icc c d) ∧
      (∀ y, a ≤ y → F y = d) ∧ (∀ z ∈ Z, ∀ y, |y-z| ≤ r → F y = c) ∧
      H F - H (const d) < η := by
  classical
  induction Z using Finset.induction_on_max generalizing a η with
  | empty =>
    exact ⟨1,const d,one_pos,continuous_const,fun _ => ⟨hcd,le_rfl⟩,
      fun _ _ => rfl,by simp,by simpa using hη⟩
  | insert z Z hz ih =>
    obtain ⟨b,hbz,hb⟩ := below hz
    obtain ⟨e,hbe,hez⟩ := exists_between hbz
    obtain ⟨r,F,hr,hF,hbF,hFr,hFc,hFt⟩ := ih hb (half_pos hη)
    obtain ⟨s,G,hs,hG,hbG,hGr,hGl,hGc,hGt⟩ :=
      h.one hcd (half_pos hη) hez (ha z (Finset.mem_insert_self _ _))
    have ho : Outward c d ((b+e)/2) F G := by
      refine ⟨hF,hG,hbF,hbG,(e-b)/2,half_pos (sub_pos.mpr hbe),
        fun y hy => hFr y ?_,fun y hy => hGl y ?_⟩ <;> linarith only [hy]
    refine ⟨min r s,F ⊓ G,lt_min hr hs,hF.min hG,ho.both_bound,?_,?_,?_⟩
    · intro y hy
      have hz' := ha z (Finset.mem_insert_self _ _)
      rw [Pi.inf_apply,hFr y (by linarith only [hbz,hz',hy]),hGr y hy,inf_idem]
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Pi.inf_apply,hGc y (hy.trans (min_le_right _ _)),inf_eq_right.mpr (hbF y).1]
      · rw [Pi.inf_apply,hFc x hx y (hy.trans (min_le_left _ _)),inf_eq_left.mpr (hbG y).1]
    · linarith only [hFt,hGt,h.add ho]

end UniqueCFT.Geometry.Sector.Level.OutwardCost
end
