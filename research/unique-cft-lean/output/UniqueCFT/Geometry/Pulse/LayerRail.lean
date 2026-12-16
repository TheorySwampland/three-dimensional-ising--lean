module

public import UniqueCFT.Geometry.Pulse.LayerSteps
import Mathlib.Tactic.Linarith

/-! Finite induction on actual rail pairs. At every inward step one
profile stays fixed, while the changing profile is raised above a flat
part at a cost of at most one thousandth of its available gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set

variable {a L β : ℝ} {f g : ℝ → ℝ}

def Clear.rails (h : Clear a L β f g) (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) :
    Rails a L where
  g := f
  k := fun y => a - g y
  pos := ha
  length := hL
  g_cont := h.upper.lip.continuous
  k_cont := continuous_const.sub h.lower.lip.continuous
  g_out _ hx := h.upper.out hx
  k_out _ hx := by rw [h.lower.out hx,sub_zero]
  gap := ⟨1024*β,by positivity,h.gap⟩

theorem Clear.guarded (h : Clear a L β f g) (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) :
    (h.rails ha hL hβ).Guarded := by
  obtain ⟨r,hr,hf⟩ := h.upper.near
  obtain ⟨s,hs,hg⟩ := h.lower.near
  refine ⟨h.upper.lip, (Lip.const a).sub h.lower.lip, min r s, lt_min hr hs, ?_⟩
  intro x hx
  have ht := hg x (hx.imp (fun he => he.trans (min_le_right _ _))
    (fun he => (sub_le_sub_left (min_le_right _ _) _).trans he))
  exact ⟨hf x (hx.imp (fun he => he.trans (min_le_left _ _))
    (fun he => (sub_le_sub_left (min_le_left _ _) _).trans he)),
    by change a-g x = a; rw [ht,sub_zero]⟩

def lower (s : Rails a L) : ℝ → ℝ := fun x => a - s.k x

theorem lower_rails (h : Clear a L β f g) (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) :
    lower (h.rails ha hL hβ) = g := by
  funext y
  exact sub_sub_cancel a (g y)

theorem eq_of_profiles {s t : Rails a L} (hf : s.g = t.g) (hg : lower s = lower t) :
    s = t := by
  have hk : s.k = t.k := funext fun x => sub_right_inj.mp (congrFun hg x)
  cases s
  cases t
  simp only at hf hk
  cases hf
  cases hk
  rfl

/-- Either a top lift or a bottom lift, with a quantitative margin
both before and after raising the platform. -/
def Lift (s t : Rails a L) (β : ℝ) : Prop :=
  (s.k = t.k ∧ Raise L β s.g t.g) ∨
  (s.g = t.g ∧ Raise L β (lower s) (lower t))

def Margin (s : Rails a L) (β : ℝ) : Prop :=
  ∀ x y, 1024*β ≤ s.k y - s.g x + (x-y)^2/a

structure Transfer (P : Rails a L → Prop) : Prop where
  flat : ∀ ha hL, P (Rails.flat ha hL)
  retreat : ∀ {s t}, s.Guarded → t.Guarded → t ≤ s → (s.g = t.g ∨ s.k = t.k) → P s → P t
  lift : ∀ {s t β}, 0 < β → s.Guarded → t.Guarded → Margin s β → Margin t β →
    Lift s t β → P s → P t

variable {P : Rails a L → Prop}

private def Represents (P : Rails a L → Prop) (f g : ℝ → ℝ) : Prop :=
  ∀ s, s.g = f → lower s = g → P s

private theorem represents_iff (s : Rails a L) :
    Represents P s.g (lower s) ↔ P s :=
  ⟨fun h => h s rfl rfl,fun h _ hf hg => (eq_of_profiles hf hg).symm ▸ h⟩

private theorem Clear.read (h : Clear a L β f g) (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) :
    Represents P f g ↔ P (h.rails ha hL hβ) := by
  have he := represents_iff (P := P) (h.rails ha hL hβ)
  rw [lower_rails] at he
  exact he

private theorem Transfer.steps (h : Transfer P) (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) :
    Steps a L β (Represents P) where
  flat := by
    have he : lower (Rails.flat ha hL) = 0 := by funext x; exact sub_self a
    have hf := (represents_iff (P := P) (Rails.flat ha hL)).mpr (h.flat ha hL)
    rw [he] at hf
    exact hf
  retreat_upper hs ht hu hp :=
    (ht.read ha hL hβ).mpr (h.retreat (hs.guarded ha hL hβ) (ht.guarded ha hL hβ)
      ⟨hu,le_rfl⟩ (.inr rfl) ((hs.read ha hL hβ).mp hp))
  retreat_lower hs ht hu hp :=
    (ht.read ha hL hβ).mpr (h.retreat (hs.guarded ha hL hβ) (ht.guarded ha hL hβ)
      ⟨le_rfl,fun y => sub_le_sub_left (hu y) _⟩ (.inl rfl) ((hs.read ha hL hβ).mp hp))
  lift_upper hs ht hu hp :=
    (ht.read ha hL hβ).mpr (h.lift hβ (hs.guarded ha hL hβ) (ht.guarded ha hL hβ)
      hs.gap ht.gap (.inl ⟨rfl,hu⟩) ((hs.read ha hL hβ).mp hp))
  lift_lower hs ht hu hp :=
    (ht.read ha hL hβ).mpr (h.lift hβ (hs.guarded ha hL hβ) (ht.guarded ha hL hβ)
      hs.gap ht.gap (.inr ⟨rfl,by rw [lower_rails,lower_rails]; exact hu⟩)
      ((hs.read ha hL hβ).mp hp))

theorem Transfer.all (h : Transfer P) {s : Rails a L} (hs : s.Guarded) : P s := by
  obtain ⟨δ,hδ,hd⟩ := s.gap
  obtain ⟨r,hr,hn⟩ := hs.near
  have hu : Profile L s.g := ⟨hs.upper,r,hr,fun x hx => (hn x hx).1⟩
  have hl : Profile L (lower s) :=
    ⟨(Lip.const a).sub hs.lower,r,hr,fun x hx => by rw [lower, (hn x hx).2, sub_self]⟩
  apply (represents_iff s).mp
  apply of_steps s.pos hu hl hδ _ (fun _ => h.steps s.pos s.length)
  intro x y
  simpa only [lower, sub_sub_cancel] using hd x y

end UniqueCFT.Geometry.Pulse.Layer
end
