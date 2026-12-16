module

public import UniqueCFT.Conformal.Pressure.Budget.Rate
public import UniqueCFT.Entropy.Pulse.NotchSwap

/-! Reflection followed by a translation exchanges the rails and fixes
the exterior caps. The estimate of the lower increment therefore uses
the very same rate and reference geometry as the upper one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse.Capped
open UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s C : ℝ} {i j b : Rails a L}

def reflection (K : Kinematics G) : Pulse.Reflection G.net G.vacuum where
  J := mirror G.base
  fixes := UniqueCFT.Modular.modularConjugation_vacuum G.base.1 G.base.2
  image U ho := by
    rw [K.mirror_image U ho]
    congr 1
    ext x
    exact ⟨fun hx => ⟨_,hx,reflect_twice x⟩, by
      rintro ⟨y,hy,rfl⟩
      rwa [mem_preimage,reflect_twice]⟩

theorem switch_tail_image (a L : ℝ) : switchRails a '' tails a L = tails a L :=
  Subset.antisymm (image_subset_iff.mpr (fun _ hx => switch_tails hx))
    (fun x hx => ⟨_,switch_tails hx,switch_twice a x⟩)

theorem switched_charge (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (ht : D.translation.op (a,0,a) G.vacuum = G.vacuum) (i j : Rails a L) :
    chargeAt G.vacuum (G.net.alg i.lower) (G.net.alg j.lower)
      (join (G.net.alg j.upper) (G.net.alg (tails a L))) =
    chargeAt G.vacuum (G.net.alg i.swap.upper) (G.net.alg j.swap.upper)
      (join (G.net.alg j.swap.lower) (G.net.alg (tails a L))) := by
  let u := UniqueCFT.Modular.Table.translation D.translation (a,0,a)
  let J := reflection K
  have hu : u G.vacuum = G.vacuum := ht
  have he (A B X : VonNeumannAlgebra H) :
      chargeAt G.vacuum (switched J u A) (switched J u B) (switched J u X) =
        chargeAt G.vacuum A B X := by
    have hv := J.J.charge_eq hΩ A B X
    rw [J.fixes] at hv
    exact (chargeAt_fixed u hΩ hu _ _ _).trans hv
  have hs {S : Set Point} (ho : IsOpen S) :
      switched J u (G.net.alg S) = G.net.alg (switchRails a '' S) :=
    switched_alg J u (fun T _ =>
      UniqueCFT.Modular.Table.translate_eq (N := G.net) D.covariant (a,0,a) T) ho
  rw [← he (G.net.alg i.swap.upper),switched_join,hs i.swap.open_upper,hs j.swap.open_upper,
    hs j.swap.open_lower,hs (open_tails _ _),i.switch_upper,j.switch_upper,j.switch_lower,
    switch_tail_image]

theorem Rate.lower (d : Rate G a ρ s C) (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (ht : D.translation.op (a,0,a) G.vacuum = G.vacuum) (hC : 0 ≤ C)
    (h : i ≤ j) (hb : j ≤ b) (hg : b.Guarded)
    (hr : ∀ x ∈ tsupport (i.k-j.k), Room b.swap 128 ρ s x) :
    chargeAt G.vacuum (G.net.alg i.lower) (G.net.alg j.lower)
      (join (G.net.alg j.upper) (G.net.alg (tails a L))) ≤
        ENNReal.ofReal (C * ∫ x, i.k x-j.k x) := by
  rw [switched_charge D hΩ ht]
  have hswap : j.swap.g-i.swap.g = i.k-j.k := by
    funext x
    simp only [Pi.sub_apply,Rails.swap_g,Layer.lower,sub_sub_sub_cancel_left]
  have hh := d.upper hΩ hC (Rails.swap_mono h) (Rails.swap_mono hb) hg.swap
    (Rails.swap_mono hb) (by rwa [hswap])
  change _ ≤ ENNReal.ofReal (C * ∫ x, (j.swap.g-i.swap.g) x) at hh
  rw [hswap] at hh
  exact hh

end UniqueCFT.Entropy.Pressure.Budget
end
