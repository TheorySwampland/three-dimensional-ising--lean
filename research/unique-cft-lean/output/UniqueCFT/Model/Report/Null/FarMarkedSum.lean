module

public import UniqueCFT.Model.Report.Null.FarMarked
public import UniqueCFT.Model.Report.Null.FarSum
public import UniqueCFT.Lattice.Report.Arc.Far.Entry
public import UniqueCFT.Lattice.Report.Arc.Far.SampleFirst

/-! Exterior expansion with actual level-three outer marks. The
external matrix may be any fixed real endomorphism, in particular
the inverse of the level-three scale map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level finite_level)
open Rigidity.Profile (Cutoff site placeGrid)
open Arc (Mark Position)
open Arc.Far
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    (Q : ∀ e : ℝ, System B ((realMode hμ hcf h hs hk hf hL hr hn e).scalar A))
    (m : ∀ e, Marker (Q e))
    (hR : ∀ e, (Q e).R = Arc.Posterior.reverse w a q T)
    (he : ∀ e, LinearMap.range (Q e).σ = Resampling.extended B w a q)
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nontrivial τ]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {d : ℕ}
    {χ ζ : Position → ℝ} {r s : ℝ}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

def outer_reading (Z : Module.End ℝ (Mark A ↥(level hcf.1 3)))
    (v : τ → Mark A ↥(level hcf.1 3)) (k : ℕ)
    (y : Rigidity.Profile.Grid (τ × Fin 3)) :=
  Arc.Far.bundle (fun j => shiftA A P.menu.A (placeGrid y j) ((m 3).M ((Z^k) (v j))))

include hR he in
theorem far_marked_sum
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q)
    (hl : let _ := localTopology P.menu.A; ∀ e, ScalarRead (A := A)
      (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 e)) (m e).L)
    (hℓ : Arc.MeanContinuous ℓ) (h₀ : ∀ X ∈ Resampling.extended B w a q, ℓ X = 0)
    (Z : Module.End ℝ (Mark A ↥(level hcf.1 3))) (v : τ → Mark A ↥(level hcf.1 3))
    (l : A →ₗ[ℝ] ℝ) (e₀ : ℝ) (hχ : Cutoff χ r) (hζ : Cutoff ζ s)
    (hd : 0 < d) (U N : ℕ) :
    let J := outer_reading hμ hcf h hs hk hf hL hr hn Q m Z v
    ∃ D' : ℕ, ∀ V : Arc.Local A P.menu.A, (∀ e < e₀, (m e).L V = 0) →
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ k (y : Rigidity.Profile.Grid (τ × Fin 3)) (ε S : ℝ),
        let x := site n k y
        let H := (n:ℝ)^k
        0 < ε → ε ≤ S → H ≤ (H*ε)^d → s*S ≤ H^U →
        ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (Rigidity.Profile.separation τ).val x →
        |Entry.lattice n χ ζ (far_sample J ℓ l) V k y ε S -
          ∑ e ∈ insert e₀ (retainedLevels hμ hcf e₀ D'),
            Entry.lattice n χ ζ (far_sample J ℓ l) ((m e).M ((m e).L V)) k y ε S| ≤ K' / H^N := by
  intro J
  let _ : FiniteDimensional ℝ (level hcf.1 3) := finite_level hμ hcf.1 3
  have hJ : Framed ((Sample.scale τ 1 (U+1)).pull (Entry.point (b := n)))
      (fun i => i.point.u) (fun i => i.point.width) (fun i => J i.n i.y) :=
    Entry.marks (E := fun _ => Mark A ↥(level hcf.1 3)) a hn
      (fun _ => (m 3).M.restrictScalars ℝ) (fun _ => Z) v
  have ho (e : ℝ) (hne : e ≠ e₀) (X : Arc.Local A P.menu.A) :
      (m e).L (X - (m e₀).M ((m e₀).L X)) = (m e).L X := by
    rw [map_sub,← LinearMap.comp_apply,
      physical_mark_orthogonal hμ hcf h hs hk hf hL hr hn Q m hR he e e₀ hne,
      LinearMap.zero_apply,sub_zero]
  refine Entry.sum_first e₀ (far_sample J ℓ l) (fun e V => (m e).M ((m e).L V))
    (fun V => ∀ e < e₀, (m e).L V = 0) (retainedLevels hμ hcf e₀)
    ?_ (fun e hne X => congrArg (m e).M (ho e hne X)) ?_ hχ hζ hn hd U N ?_
  · intro X Y k y z
    simp only [far_sample,map_sub]
  · exact fun X hx e he' => (ho e he'.ne X).trans (hx e he')
  exact far_marked hμ hcf h hs hk hf hL hr hn Q m hR he hq hp hl
    Entry.point hJ hℓ h₀ l e₀

end UniqueCFT.Report.Null
end
