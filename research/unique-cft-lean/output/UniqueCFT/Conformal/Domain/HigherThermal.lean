module

public import UniqueCFT.Conformal.Domain.HigherTube
public import UniqueCFT.Conformal.Domain.HigherWindow
public import UniqueCFT.Conformal.Magnetic.LocalFlow

/-! Two uniform localization boxes imply a modular thermal estimate
for any limit of self-adjoint local vacuum vectors. No uniform bound
on the operator norms of the approximants is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter GNS.Spectrum QFTInfra.WightmanAxiom UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology Real

variable {R : WightmanFamily 2} {M N : ℝ → VonNeumannAlgebra (GNS.space R)}
    {f : ℝ → ℝ} {x : ℝ → GNS.space R}

def SelfAdjointSource (M : ℝ → VonNeumannAlgebra (GNS.space R))
    (x : ℝ → GNS.space R) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ A : ℕ → GNS.space R →L[ℂ] GNS.space R,
    (∀ n, A n ∈ M h ∧ IsSelfAdjoint (A n)) ∧
    Tendsto (fun n => A n (GNS.vacuum R)) atTop (𝓝 (x h))

namespace ScaledFits

variable (hm : ScaledFits M N) (hp : ScaledFits M (fun h => (N h).commutant))
    (hs : ∀ s ∈ tsupport f, |s| ≤ 1)

include hm hp hs

theorem local_boxes :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ A ∈ M h,
      (Axes.scaledTube R hh).LocalBoxes
        (vacuumPairs (N h) (GNS.vacuum R)) (vacuumPairs (N h).commutant (GNS.vacuum R))
        (A (GNS.vacuum R)) (star A (GNS.vacuum R)) f d L := by
  obtain ⟨d,L,hd,hL,he⟩ := hm.edge
  obtain ⟨d',L',hd',_,he'⟩ := hp.edge
  refine ⟨min d d',max L L',lt_min hd hd',hL.trans_le (le_max_left _ _),?_⟩
  filter_upwards [he,he'] with h h₁ h₂
  intro hh A hA s hsf
  exact ⟨h₁ hh _ _ (min_le_left _ _) (le_max_left _ _) A hA s (hs s hsf),
    h₂ hh _ _ (min_le_right _ _) (le_max_right _ _) A hA s (hs s hsf)⟩

theorem thermal (hx : SelfAdjointSource M x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hN : StandardAt (N h) (GNS.vacuum R),
      ThermalTail (tomitaResolution hN.1 hN.2) (timeHeat R) f h (x h) ‖x h‖ c := by
  obtain ⟨d,L,hd,hL,hbox⟩ := hm.local_boxes hp hs
  let c := π * intervalRate d L ^ 3
  refine ⟨c,mul_pos Real.pi_pos (pow_pos (intervalRate_pos hd hL) _),?_⟩
  filter_upwards [hbox,hx,self_mem_nhdsWithin] with h he hx' (hh : 0 < h)
  obtain ⟨A,hA,ht⟩ := hx'
  intro hN
  let P := tomitaResolution hN.1 hN.2
  have hb (j : ℕ) :
      ThermalTail P (timeHeat R) f h (A j (GNS.vacuum R)) ‖A j (GNS.vacuum R)‖ c :=
    (he hh _ (hA j).1).thermal (tomitaSplit hN.1 hN.2)
      (tomita_local_bound hN.1 hN.2) (tomita_commutant_bound hN.1 hN.2)
      le_rfl (by rw [(hA j).2.star_eq]) hd hL
  intro n s hsf u hu hu'
  have hcont : Continuous (fun y => P.high n ((timeHeat R).T (h*u)
      ((GNS.timeGroup R time).U (h*s) y))) :=
    (P.high n).continuous.comp (((timeHeat R).T (h*u)).continuous.comp
      ((GNS.timeGroup R time).U (h*s)).continuous)
  exact le_of_tendsto_of_tendsto (((hcont.tendsto _).comp ht).norm)
    ((ht.norm.const_mul 2).mul_const _) (Eventually.of_forall fun j => hb j n s hsf u hu hu')

end ScaledFits
end UniqueCFT.Diamond.Domain
end
