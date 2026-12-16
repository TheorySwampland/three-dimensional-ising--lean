module

public import UniqueCFT.Geometry.Pulse.LayerPath
import Mathlib.Tactic.Linarith

/-! A finite induction principle for two parallel rails. Coordinates
are signed displacements from the flat pair, positive toward the inside
on each side. The full cross-gap is preserved up to two layer heights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

/-- The common buffer is strictly greater than a thousand layer heights. -/
structure Clear (a L β : ℝ) (f g : ℝ → ℝ) : Prop where
  upper : Profile L f
  lower : Profile L g
  gap : ∀ x y, 1024*β ≤ a - g y - f x + (x-y)^2/a

/-- Allowed local moves: retreating either side, or lifting a profile
with a compact change above a flat part of the old profile. -/
structure Steps (a L β : ℝ) (P : (ℝ → ℝ) → (ℝ → ℝ) → Prop) : Prop where
  flat : P 0 0
  retreat_upper : ∀ {f g u}, Clear a L β f g → Clear a L β u g → u ≤ f → P f g → P u g
  retreat_lower : ∀ {f g v}, Clear a L β f g → Clear a L β f v → v ≤ g → P f g → P f v
  lift_upper : ∀ {f g u}, Clear a L β f g → Clear a L β u g → Raise L β f u → P f g → P u g
  lift_lower : ∀ {f g v}, Clear a L β f g → Clear a L β f v → Raise L β g v → P f g → P f v

variable {a L β δ : ℝ} {f g u v : ℝ → ℝ} {P : (ℝ → ℝ) → (ℝ → ℝ) → Prop}

theorem Clear.mono (h : Clear a L β f g) (hu : Profile L u) (hv : Profile L v)
    (h₁ : u ≤ f) (h₂ : v ≤ g) : Clear a L β u v :=
  ⟨hu,hv,fun x y => (h.gap x y).trans
    (add_le_add_left (sub_le_sub (sub_le_sub_left (h₂ y) _) (h₁ x)) _)⟩

theorem Steps.finish (h : Steps a L β P) (ha : 0 < a) (hβ : 0 < β)
    (hm : 1024*β ≤ a) (hd : 1026*β ≤ δ)
    (hf : Profile L f) (hg : Profile L g)
    (hf' : Shoulder L β f) (hg' : Shoulder L β g)
    (gap : ∀ x y, δ ≤ a - g y - f x + (x-y)^2/a) : P f g := by
  let F := stage L β f
  let G := stage L β g
  have hF (n : ℕ) : Profile L (F n) := hf'.profile hβ hf.lip n
  have hG (n : ℕ) : Profile L (G n) := hg'.profile hβ hg.lip n
  have h₀ : Clear a L β 0 0 := by
    refine ⟨Profile.zero _,Profile.zero _,fun x y => ?_⟩
    simpa using hm.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg (x-y)) ha.le))
  have h₁ := h₀.mono (hF 0) (Profile.zero _) (stage_initial _ _ _) le_rfl
  have h₂ (i j : ℕ) : Clear a L β (F i) (G j) := by
    refine ⟨hF i,hG j,fun x y => ?_⟩
    have he : F i x ≤ f x + β := stage_le hβ _ _ _ _
    have he' : G j y ≤ g y + β := stage_le hβ _ _ _ _
    linarith only [he,he',hd,gap x y]
  have hstart : P (F 0) (G 0) :=
    h.retreat_lower h₁ (h₂ 0 0) (stage_initial _ _ _)
      (h.retreat_upper h₀ h₁ (stage_initial _ _ _) h.flat)
  have hupper (i : ℕ) : P (F i) (G 0) := by
    induction i with
    | zero => exact hstart
    | succ i ih => exact h.lift_upper (h₂ i 0) (h₂ _ 0) (hf'.raise hβ hf.lip i) ih
  have hboth (i j : ℕ) : P (F i) (G j) := by
    induction j with
    | zero => exact hupper i
    | succ j ih => exact h.lift_lower (h₂ i j) (h₂ i _) (hg'.raise hβ hg.lip j) ih
  obtain ⟨i,hi⟩ := hf'.finish hβ hf
  obtain ⟨j,hj⟩ := hg'.finish hβ hg
  have hx := (h₂ i j).mono hf (hG j) hi le_rfl
  exact h.retreat_lower hx (hx.mono hf hg le_rfl hj) hj
    (h.retreat_upper (h₂ i j) hx hi (hboth i j))

/-- A single choice of layer height keeps all intermediate profiles
guarded. No continuity of `P` under decreasing intersections is needed. -/
theorem of_steps (ha : 0 < a) (hf : Profile L f) (hg : Profile L g)
    (hd : 0 < δ) (gap : ∀ x y, δ ≤ a - g y - f x + (x-y)^2/a)
    (h : ∀ β > 0, Steps a L β P) : P f g := by
  obtain ⟨r,hr,fr⟩ := hf.near
  obtain ⟨s,hs,gs⟩ := hg.near
  let β := min (min r s) (min (a/1024) (δ/1026))
  have hβ : 0 < β := by unfold β; positivity
  have hv : β ≤ min r s := min_le_left _ _
  have hw : β ≤ min (a/1024) (δ/1026) := min_le_right _ _
  have h₁ := hv.trans (min_le_left _ _)
  have h₂ := hv.trans (min_le_right _ _)
  refine (h β hβ).finish ha hβ ?_ ?_ hf hg ?_ ?_ gap
  · linarith only [hw.trans (min_le_left _ _)]
  · linarith only [hw.trans (min_le_right _ _)]
  · exact fun x hx => fr x (hx.imp (fun he => he.trans h₁)
      (fun he => (sub_le_sub_left h₁ _).trans he))
  · exact fun x hx => gs x (hx.imp (fun he => he.trans h₂)
      (fun he => (sub_le_sub_left h₂ _).trans he))

end UniqueCFT.Geometry.Pulse.Layer
end
