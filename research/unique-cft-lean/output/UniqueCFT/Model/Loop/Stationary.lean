module

public import UniqueCFT.Model.Loop.Comparison

/-! The actual endpoints also carry a retained slope limit and
the tested angular work. Both are available at the moment the
four short circular arcs must be paid for. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Real Entropy Entropy.Sweep Entropy.Pulse
open Selection Selection.Loop Selection.FiniteArm GNS.Spectrum UniqueCFT.Geometry
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : AngularProfile}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {I : ℝ → ℝ → ℝ → ℝ} {T : ℕ → ℕ} {A q c : ℝ}

/-- Geometric estimates used only at a fixed reconstructed tangent with
its finite and half-infinite lattice contacts already recovered. -/
structure EndpointTransfer (ν : CriticalState) (p : NormalizationTest) (Q : AngularProbe P Ω)
    (h : LoopData P (planeEntropy ν) (log 2)) (T : ℕ → ℕ) (C : ℝ) : Prop where
  shape : ∀ {μ : FieldLaw} {a t : ℕ → ℝ} {R : WightmanFamily 2}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R},
    ∀ {k : ℕ → ℕ}, FixedArmLimit hμ hR P.α t → RetainedLimit ν P C t →
      Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t → Q.ShapeLimit h t
  contact : ∀ {μ : FieldLaw} {a t u : ℕ → ℝ} {R : WightmanFamily 2}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R},
    FixedArmLimit hμ hR P.α t → FixedArmLimit hμ hR P.α u →
    Tendsto (fun j => (Q.column h (t j)).contact - (Q.column h (u j)).contact) atTop (𝓝 0)
  roll : ∀ {μ : FieldLaw} {a t u : ℕ → ℝ} {R : WightmanFamily 2}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R},
    FixedArmLimit hμ hR P.α t → FixedArmLimit hμ hR P.α u →
    Collar.Rolls atTop (Q.column h ∘ t) (Q.column h ∘ u)

theorem AngularInput.endpoint_comparison
    (h : AngularInput ν P I (fun i => pairWork ν (P.scale i)))
    (hr : Reserve P.p h.reserve P.η) (hp : P.p ≤ 1/12)
    (ha : AngularProbe.ArmBudget ν P h.reserve)
    (hl : Q.localRadii) (hi : Q.innerSupport)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hf : FixedOn p (equalitySet (magneticOrbit ν p) P.table T))
    (hn : ∀ μ : FieldLaw, lawProfile μ ∈ equalitySet (magneticOrbit ν p) P.table T →
      ∃ (a : ℕ → ℝ) (R : WightmanFamily 2) (hμ : IsSubsequentialScalingLimit ν p a μ)
        (hR : IsWightmanReconstruction μ R),
        NetSaturation (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ))
    {d : LoopData P (planeEntropy ν) (log 2)} (hg : EndpointTransfer ν p Q d T h.reserve) :
    Q.Comparison (magneticOrbit ν p) T (fun i => pairWork ν (P.scale i)) := by
  intro k t u x hk ht hu hx hy
  obtain ⟨μ, hμ, rfl⟩ := exists_law_of_magneticOrbit_tendsto ht.time hx
  have he := recognizes_equality_set k t (lawProfile μ) hk ht.toQuietSequence hx
  obtain ⟨Δ, hs, _⟩ := hf.dimension hμ he
  obtain ⟨a,R,h₀,hR,hz⟩ := hn μ he
  obtain ⟨ft,rt⟩ := h.fixed_arms hr hp ha hk.tendsto_atTop ht.toQuietSequence hx hs h₀ hR hz
  obtain ⟨fu,ru⟩ := h.fixed_arms hr hp ha hk.tendsto_atTop hu.toQuietSequence hy hs h₀ hR hz
  have st := hg.shape ft rt ht
  have su := hg.shape fu ru hu
  obtain ⟨e,he⟩ := (st.local_limit ht hw hl hi ha rt).realize hl
  obtain ⟨f,hf⟩ := (su.local_limit hu hw hl hi ha ru).realize hl
  refine ⟨e,f,?_⟩
  rw [he,hf]
  exact st.original_difference su (hg.contact ft fu) (hg.roll ft fu) (hg.roll fu ft)

end UniqueCFT
end
