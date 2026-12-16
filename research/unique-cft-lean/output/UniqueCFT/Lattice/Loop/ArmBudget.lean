module

public import UniqueCFT.Lattice.Loop.ShapeBudget
public import UniqueCFT.Lattice.Loop.ForceParameter

/-! The two one-radius bounds at a quiet endpoint use exactly the
sector and polygon estimates already used in the first variation.
The sector estimate on the doubled aperture restricts to the actual
table without changing its constants or its smoothing parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set Real MeasureTheory QFTModel.Ising3D Entropy Entropy.Sweep Loop FiniteArm

variable {ν : CriticalState} {P : AngularProfile} {C δ L : ℝ}

theorem Loop.FilletBudget.arms (x : FilletBudget ν P C)
    (ha : FarArmBound ν P.α (2*P.η) x.c x.D x.K x.A)
    (hl : PolygonLoss ν P.α P.p C P.η δ L) (hd : 0 < δ) (hL : 0 ≤ L) :
    AngularProbe.ArmBudget ν P C :=
  ⟨⟨x.c,x.D,x.K,x.A,x.edge,x.inside,x.length,x.annulus,x.loss,
    fun β hb => ha β ⟨hb.1,by linarith only [hb.1,hb.2]⟩⟩,⟨δ,L,hd,hL,hl⟩⟩

namespace AngularProbe

variable {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {t : ℕ → ℝ} {T k : ℕ → ℕ} {A q c : ℝ} {h : LoopData P (planeEntropy ν) (log 2)}

theorem ArmBudget.wing (ha : ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (Q : AngularProbe P Ω) : Q.WingLimit (planeEntropy ν) t := by
  obtain ⟨c,D,K,A,hc,hc',hD,hK,hA,hf⟩ := ha.sector
  obtain ⟨δ,L,hd,hL,hp⟩ := ha.polygon
  exact hr.wing Q hf hc hc' hD hK hA hp hd hL

/-- The original upper contact and the two repairs need only vanish
after testing. A logarithmic growth bound on the unweighted charge
would give this, but is unnecessary for a general secant modulus. -/
theorem Endpoint.local_of_arms
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (hu : VanishingMajorant iteratedTail (Q.law t) (Q.upperPrice (planeEntropy ν) t))
    {K : ℝ} (hk : 1 ≤ K)
    (hm : ∀ d ∈ ({K, 2*K} : Set ℝ), ∀ a : RepairAperture P,
      a.angle =ᶠ[atTop] (fun i => d * P.scale i) →
      VanishingMajorant iteratedTail (Q.law t) (Q.repairPrice h a t)) :
    Q.LocalLimit h t := by
  obtain ⟨hp,hn,hx⟩ := (ha.wing hr Q).all h hl hs
  obtain ⟨h₁,h₂,h₃⟩ := he.tail_cost hw hl hs h (planeWorkCover h)
  have hd := planeExteriorDecay ν
  exact LocalLimit.of_multiplier
    (contact_limit hd ⟨hp.wedge,hp.sweep,h₁⟩ ⟨hn.wedge,hn.sweep,h₂⟩
      ⟨hx.wedge,hx.sweep,h₃⟩ hu) hk
    (fun a ha => repair_limit hd (hm K (by simp) a ha))
    (fun a ha => repair_limit hd (hm (2*K) (by simp) a ha))

end AngularProbe
end UniqueCFT.Selection
end
