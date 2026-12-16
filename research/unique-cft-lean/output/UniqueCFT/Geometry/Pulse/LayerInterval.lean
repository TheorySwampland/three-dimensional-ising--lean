module

public import UniqueCFT.Geometry.Pulse.LayerSingle
public import UniqueCFT.Geometry.Pulse.LayerRail

/-! Interval-by-interval lifting on pairs of rails. At an intermediate
step the raised rail is pointwise no higher than its final value, so
the full quantitative margin of the final pair remains available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

variable {a L β : ℝ} {s t : Rails a L} {P : Rails a L → Prop}

def SingleLift (s t : Rails a L) (β : ℝ) : Prop :=
  (s.k = t.k ∧ Single L β s.g t.g) ∨
  (s.g = t.g ∧ Single L β (lower s) (lower t))

theorem clear_of_guarded (hs : s.Guarded) (hm : Margin s β) :
    Clear a L β s.g (lower s) := by
  obtain ⟨r,hr,he⟩ := hs.near
  refine ⟨⟨hs.upper,r,hr,fun x hx => (he x hx).1⟩,
    ⟨(Lip.const a).sub hs.lower,r,hr,fun x hx => ?_⟩,?_⟩
  · rw [lower, (he _ hx).2,sub_self]
  · intro x y
    simpa only [lower,sub_sub_cancel] using hm x y

theorem Clear.rail_margin {f g : ℝ → ℝ} (h : Clear a L β f g)
    (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) : Margin (h.rails ha hL hβ) β :=
  h.gap

theorem Lift.induction (h : Lift s t β) (hβ : 0 < β) (hs : s.Guarded) (ht : t.Guarded)
    (hm : Margin s β) (hn : Margin t β) (hp : P s)
    (step : ∀ {i j : Rails a L}, i.Guarded → j.Guarded → Margin i β → Margin j β →
      SingleLift i j β → P i → P j) : P t := by
  have hu := clear_of_guarded hs hm
  have hv := clear_of_guarded ht hn
  have ha := s.pos
  have hL := s.length
  rcases h with ⟨he,hr⟩ | ⟨he,hr⟩
  · have h₀ : lower s = lower t := by unfold lower; rw [he]
    let Q (f : ℝ → ℝ) := ∀ i : Rails a L, i.g = f → lower i = lower t → P i
    have hq : Q s.g := fun i hi hk => (eq_of_profiles hi (hk.trans h₀.symm)).symm ▸ hp
    refine hr.induction hu.upper hv.upper hq ?_ t rfl rfl
    intro f g hf hg _ hg' hd hf' i hi hk
    have hv' := hv.mono hg hv.lower hg' le_rfl
    have hu' := hv.mono hf hv.lower (hd.mono.trans hg') le_rfl
    have hx := hf' (hu'.rails ha hL hβ) rfl (lower_rails hu' ha hL hβ)
    have hy := step (hu'.guarded ha hL hβ) (hv'.guarded ha hL hβ)
      (hu'.rail_margin ha hL hβ) (hv'.rail_margin ha hL hβ) (.inl ⟨rfl,hd⟩) hx
    have hz : hv'.rails ha hL hβ = i :=
      eq_of_profiles hi.symm ((lower_rails hv' ha hL hβ).trans hk.symm)
    exact hz ▸ hy
  · let Q (f : ℝ → ℝ) := ∀ i : Rails a L, i.g = t.g → lower i = f → P i
    have hq : Q (lower s) := fun i hi hk => (eq_of_profiles (hi.trans he.symm) hk).symm ▸ hp
    refine hr.induction hu.lower hv.lower hq ?_ t rfl rfl
    intro f g hf hg _ hg' hd hf' i hi hk
    have hv' := hv.mono hv.upper hg le_rfl hg'
    have hu' := hv.mono hv.upper hf le_rfl (hd.mono.trans hg')
    have hx := hf' (hu'.rails ha hL hβ) rfl (lower_rails hu' ha hL hβ)
    have hy := step (hu'.guarded ha hL hβ) (hv'.guarded ha hL hβ)
      (hu'.rail_margin ha hL hβ) (hv'.rail_margin ha hL hβ)
      (.inr ⟨rfl,by rw [lower_rails,lower_rails]; exact hd⟩) hx
    have hz : hv'.rails ha hL hβ = i :=
      eq_of_profiles hi.symm ((lower_rails hv' ha hL hβ).trans hk.symm)
    exact hz ▸ hy

end UniqueCFT.Geometry.Pulse.Layer
end
