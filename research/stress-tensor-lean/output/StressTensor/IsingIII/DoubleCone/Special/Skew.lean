module

public import StressTensor.IsingIII.DoubleCone.Special.Local

/-! Every two compact words fit into three displaced charts of a common
scale. Interpolation gives skew symmetry at the origin on all compact words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

open WardCharge.Observable.Local (generatorGraph mem_generatorGraph generatorGraph_iff_pairing
  derivative_of_total_pairing)
variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

variable {K : Set (Point 2)}

theorem compress (hK : IsCompact K) (b : ℝ) (hb : b • ex ∈ cone) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, r • x + b • ex ∈ cone := by
  have hc : Continuous (fun p : ℝ × Point 2 => p.1 • p.2 + b • ex) := by fun_prop
  refine hK.eventually_forall_of_forall_eventually fun x _ =>
    (hc.tendsto (0,x)).eventually (isOpen_cone.mem_nhds ?_)
  simpa only [zero_smul, zero_add] using hb

theorem triple_cover (hK : IsCompact K) :
    ∃ r a : ℝ, 0 < r ∧ K ⊆ region r a ∧ K ⊆ region r (2*a) ∧ K ⊆ region r (3*a) := by
  have he (b : ℝ) (hb : |b| < 1) : b • ex ∈ cone := by
    simpa [cone, ex, Real.sqrt_sq_eq_abs] using hb
  have h₁ := compress hK (1/2) (he _ (by norm_num))
  have h₂ := compress hK 0 (he _ (by norm_num))
  have h₃ := compress hK (-1/2) (he _ (by norm_num))
  obtain ⟨r,hr,h₁',h₂',h₃'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (h₁.and (h₂.and h₃)))).exists
  have hp : 0 < r := hr
  let a := (1/2 : ℝ) / r
  have ha : r * a = 1/2 := by dsimp [a]; field_simp
  have hd (s : ℝ) : displacement r s = (1 - r*s) • ex := by
    rw [displacement, smul_smul, sub_smul, one_smul]
  refine ⟨r,a,hp,?_,?_,?_⟩
  · intro x hx
    change r • x + displacement r a ∈ cone
    rw [hd, show 1 - r*a = 1/2 by linarith]
    exact h₁' x hx
  · intro x hx
    change r • x + displacement r (2*a) ∈ cone
    rw [hd, show 1 - r*(2*a) = 0 by linarith]
    exact h₂' x hx
  · intro x hx
    change r • x + displacement r (3*a) ∈ cone
    rw [hd, show 1 - r*(3*a) = -1/2 by linarith]
    exact h₃' x hx

include hσ in
theorem skew (i : Fin 3) (hf : IsCompactFamily F) (hg : IsCompactFamily G) :
    SkewAt R Δ i 0 hf hg := by
  let K := (⋃ j, tsupport ⇑(F j)) ∪ (⋃ j, tsupport ⇑(G j))
  have hc : IsCompact K :=
    (isCompact_iUnion (fun j => (hf j).isCompact)).union
      (isCompact_iUnion (fun j => (hg j).isCompact))
  obtain ⟨r,a,hr,h₁,h₂,h₃⟩ := triple_cover hc
  have hs (b : ℝ) (hb : K ⊆ region r b) : SkewAt R Δ i b hf hg := by
    refine skew_local hσ hr i (fun j => ⟨hf j,?_⟩) (fun j => ⟨hg j,?_⟩)
    · exact fun _ h => hb (Or.inl (Set.mem_iUnion.mpr ⟨j,h⟩))
    · exact fun _ h => hb (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
  exact skew_interpolate (hs a h₁) (hs (2*a) h₂) (hs (3*a) h₃)

#check @compress
#print axioms compress
#check @triple_cover
#print axioms triple_cover
#check @skew
#print axioms skew

end StressTensor.IsingIII.DoubleCone.Special
end
