module

public import UniqueCFT.Conformal.Pressure.Background
public import UniqueCFT.Entropy.Pulse.NotchCharge

/-! Localizing an opening cost in a planar patch. Applying the mixed
inequality twice in the same direction supplies the comparison on a
background that may be signed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Geometry Geometry.Wedge Pulse.Capped UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

theorem MixedCut.reflected_cost (h : MixedCut G)
    (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1) :
    ReflectedCost G.net G.vacuum := by
  rintro g c X hg ⟨M,hM⟩ ha
  have hd : Direction (radiusProfile g c) :=
    ⟨fun _ => abs_nonneg _,(hg.sub continuous_const).abs,
      M + |c|, fun x => (abs_sub _ _).trans (add_le_add (hM x) le_rfl)⟩
  have hb : Allowed (-(Wedge.const c + radiusProfile g c)) :=
    bounded_background ⟨|c|,fun _ => le_rfl⟩ hd
  have hc := outward_mixed K hΩ h (w := Wedge.const c - radiusProfile g c)
    (by rwa [sub_add_cancel]) hd hd (X := X) (by rwa [sub_add_cancel])
  rw [stepCost,stepCost,sub_add_cancel] at hc
  exact hc

end UniqueCFT.Entropy.Pressure
end
