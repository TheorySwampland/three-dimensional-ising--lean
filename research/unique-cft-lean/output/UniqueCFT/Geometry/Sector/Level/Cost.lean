module

public import UniqueCFT.Geometry.Sector.Level.Basic
import Mathlib.Tactic.Linarith

/-! A nonnegative price for a profile above its baseline. Restriction
to a closed set keeps the values on the boundary, so no choice of
one-sided representative enters the calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}


def flat (c : ℝ) : ℝ → ℝ := fun _ => c

def cost (H : (ℝ → ℝ) → ℝ) (c : ℝ) (F : ℝ → ℝ) := H (flat c) - H F

def restrict (c : ℝ) (A : Set ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ A then F x else c

theorem restrict_in {x : ℝ} (hx : x ∈ A) : restrict c A F x = F x := by simp [restrict,hx]
theorem restrict_out {x : ℝ} (hx : x ∉ A) : restrict c A F x = c := by simp [restrict,hx]

theorem Band.le (h : Band c d F) : c ≤ d := (h.bounds 0).1.trans (h.bounds 0).2

theorem Band.up (h : Band c d F) (he : d ≤ b) : Band c b F :=
  ⟨h.regular,fun y => ⟨(h.bounds y).1,(h.bounds y).2.trans he⟩⟩

theorem Band.down (h : Band c d F) (he : a ≤ c) : Band a d F :=
  ⟨h.regular,fun y => ⟨he.trans (h.bounds y).1,(h.bounds y).2⟩⟩

theorem flat_band (h : a ∈ Icc c d) : Band c d (flat a) :=
  ⟨upperSemicontinuous_const, fun _ => h⟩

theorem Band.sup (hf : Band c d F) (hg : Band c d G) : Band c d (F ⊔ G) :=
  ⟨hf.regular.sup hg.regular,fun y => ⟨(hf.bounds y).1.trans (le_sup_left),
    sup_le (hf.bounds y).2 (hg.bounds y).2⟩⟩

theorem Band.inf (hf : Band c d F) (hg : Band c d G) : Band c d (F ⊓ G) :=
  ⟨hf.regular.inf hg.regular,fun y => ⟨le_inf (hf.bounds y).1 (hg.bounds y).1,
    inf_le_left.trans (hf.bounds y).2⟩⟩

theorem Band.restrict (hf : Band c d F) (hA : IsClosed A) :
    Band c d (Level.restrict c A F) := by
  constructor
  · intro x y hy
    by_cases hx : x ∈ A
    · rw [restrict_in hx] at hy
      filter_upwards [hf.regular x y hy] with t ht
      by_cases hu : t ∈ A
      · rwa [restrict_in hu]
      rw [restrict_out hu]
      exact (hf.bounds t).1.trans_lt ht
    rw [restrict_out hx] at hy
    filter_upwards [hA.isOpen_compl.mem_nhds hx] with t ht
    rwa [restrict_out (show t ∉ A from ht)]
  intro x
  by_cases hx : x ∈ A
  · rw [restrict_in hx]
    exact hf.bounds x
  rw [restrict_out hx]
  exact left_mem_Icc.mpr hf.le

theorem Laws.cost_mono (h : Laws H) (hc : 0 < c) (hf : Band c d F)
    (hg : Band c d G) (he : F ≤ G) : cost H c F ≤ cost H c G :=
  sub_le_sub_left (h.mono hc hf hg he) _

theorem Laws.cost_nonneg (h : Laws H) (hc : 0 < c) (hf : Band c d F) :
    0 ≤ cost H c F := sub_nonneg.mpr
  (h.mono hc (flat_band (left_mem_Icc.mpr hf.le)) hf (fun x => (hf.bounds x).1))

theorem Laws.cut (h : Laws H) (hc : 0 < c) (hf : Band c d F)
    (hg : Band c d G) (hab : a < b)
    (hl : ∀ x, a ≤ x → F x = c) (hr : ∀ x, x ≤ b → G x = c) :
    cost H c (F ⊔ G) = cost H c F + cost H c G := by
  have he := h.split (z := (a+b)/2) (η := (b-a)/2) hc (by linarith) hf hg
    (fun x hx => hl x (by linarith only [hx])) (fun x hx => hr x (by linarith only [hx]))
  unfold cost flat
  linarith only [he]

end UniqueCFT.Geometry.Sector.Level
end
