module

public import UniqueCFT.Lattice.Reserve.Odds

/-! Uniform odds for finite families of local continuous measurements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Reserve

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Mixing
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set (Point 2)} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem spin_family (ν : CriticalState) (p : NormalizationTest) {e : ℝ} (he : 0 < e)
    {F : ι → TemperedField → ℝ} (hf : ∀ i, Window U (F i)) :
    ∃ S : Finset Site, (∀ x ∈ S, latticePoint e x ∈ U) ∧
      ∀ i, SpinLocal S (F i ∘ normalizedMagnetization ν p e) := by
  choose A hA hF using fun i => (hf i).spin ν p he
  refine ⟨Finset.univ.biUnion A, ?_, fun i => (hF i).mono ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hA i x hi
  · exact fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

theorem exists_window_odds (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hU : Bornology.IsBounded U) (hsep : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ι → TemperedField → ℝ) (H : κ → TemperedField → ℝ),
      (∀ i, Window U (F i)) → (∀ j, Window V (H j)) →
      CrossRatioBound (fun i j => ∫ ω, |F i ω| * |H j ω| ∂μ.toMeasure) C := by
  obtain ⟨C, hC, ε, hε, hc⟩ := exists_physical_odds ν hU hsep
  refine ⟨C, hC, ?_⟩
  intro F H hf hh
  let X (n : ℕ) := normalizedMagnetization ν p (a n)
  apply CrossRatioBound.of_tendsto (l := atTop)
    (P := fun n i j => ∫ σ, |F i (X n σ)| * |H j (X n σ)| ∂ν.val.toMeasure)
  · intro i j
    obtain ⟨f, he⟩ := (hf i).abs.bounded
    obtain ⟨g, he'⟩ := (hh j).abs.bounded
    have e (ω) : |F i ω| * |H j ω| = (f * g) ω :=
      congrArg₂ (· * ·) (congrFun he ω) (congrFun he' ω)
    simp_rw [e]
    exact tendsto_integral hμ (f * g)
  · filter_upwards [hμ.1.2.eventually_le_const hε] with n hn
    obtain ⟨S, hs, lf⟩ := spin_family ν p (hμ.1.1 n) hf
    obtain ⟨T, ht, lh⟩ := spin_family ν p (hμ.1.1 n) hh
    exact spin_table (ν := ν) (hc _ (hμ.1.1 n) hn S T hs ht)
      (fun i => (lf i).abs) (fun j => (lh j).abs)
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)

end UniqueCFT.Coupling.Reserve

end
