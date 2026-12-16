module

public import UniqueCFT.Conformal.Domain.HigherThermal

/-! The scaled localization estimate supplies the complete sequence
of skew generator powers for the bounded derivative construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter QFTInfra.WightmanAxiom UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Diamond.Domain
open scoped Topology ContDiff

variable {R : WightmanFamily 2} {M N : ℝ → VonNeumannAlgebra (GNS.space R)}
    {f g : ℝ → ℝ} {x : ℝ → GNS.space R}

def localSkew (N : ℝ → VonNeumannAlgebra (GNS.space R)) (h : ℝ) (ξ : GNS.space R) :=
  deriv (fun t => localFlow (GNS.vacuum R) N h t ξ) 0

theorem localSkew_eq {h : ℝ} (hn : StandardAt (N h) (GNS.vacuum R)) :
    localSkew N h = (tomita hn.1 hn.2).J := by
  funext y
  simp only [localSkew,localFlow_eq hn]
  rfl

theorem powers_of_scaled_fits (hm : ScaledFits M N)
    (hp : ScaledFits M (fun h => (N h).commutant))
    (hn : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (N h) (GNS.vacuum R))
    (hx : SelfAdjointSource M x) (hb : ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖x h‖ ≤ C * g h)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : ∀ s ∈ tsupport f, |s| ≤ 1) :
    ∃ W, Powers (localFlow (GNS.vacuum R) N)
      (fun h => window (GNS.timeGroup R Diamond.time) f h (x h)) g W := by
  obtain ⟨c,hc₀,he⟩ := hm.thermal hp hs hx
  let v := fun h => window (GNS.timeGroup R Diamond.time) f h (x h)
  let W := fun h (j : ℕ) => (localSkew N h)^[j] (v h)
  refine ⟨W,powers_of_localFlow hn (Eventually.of_forall fun _ => rfl) ?_ ?_⟩
  · filter_upwards [hn,he,self_mem_nhdsWithin] with h hN ht (hh : 0 < h)
    intro j
    have hd := ((ht hN).iterate (Resolution.tomita_invariant hN.1 hN.2)
      hf hc hh le_rfl hc₀ j).1
    simp only [W,localFlow_eq hN,localSkew_eq hN,Function.iterate_succ_apply']
    exact hd
  · intro j
    obtain ⟨C,hC⟩ := hb
    refine ⟨|ThermalTail.cost c f j| * C,?_⟩
    filter_upwards [hn,he,hC,self_mem_nhdsWithin] with h hN ht hB (hh : 0 < h)
    have hb' := ((ht hN).iterate (Resolution.tomita_invariant hN.1 hN.2)
      hf hc hh le_rfl hc₀ j).2
    unfold W
    rw [localSkew_eq hN,mul_assoc]
    exact hb'.trans (mul_le_mul (le_abs_self _) hB (norm_nonneg _) (abs_nonneg _))

end UniqueCFT.Magnetic
end
