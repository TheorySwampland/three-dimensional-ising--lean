module

public import StressTensor.ParityBridge.Sandwich
public import StressTensor.Color.Align

/-! Every two nonzero lowest vectors have a nonvanishing paired
matrix element on every sufficiently long open annulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y : Space μ}

theorem eventual_nonzero_sandwich (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∃ (k : ℕ) (e : Fin k → Fin 4) (F : Fin k → RealTest),
      Paired e ∧ (∀ i, Probe (F i)) ∧
      (∀ i, tsupport ⇑(F i) ⊆ outside (Real.exp (-t)) ∩ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) ∧
      sandwich hcf.1 t x y (word e F) ≠ 0 := by
  obtain ⟨n,m,c,d,f,g,hp,hf,hfo,hfd,hxf,hg,hgi,hgd,hyg⟩ := Color.aligned hx hy nx ny
  filter_upwards [eventually_sandwich hx hy hp hf hfo hfd hxf hg hgi hgd hyg] with t h
  exact ⟨m+n,Fin.append d c,Fin.append g (fun i => dilate Δ t (f i)),h⟩

theorem nonzero_sandwich (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ (k : ℕ) (e : Fin k → Fin 4) (F : Fin k → RealTest),
      Paired e ∧ (∀ i, Probe (F i)) ∧
      (∀ i, tsupport ⇑(F i) ⊆ outside (Real.exp (-t)) ∩ inside 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j))) ∧
      sandwich hcf.1 t x y (word e F) ≠ 0 :=
  ((eventually_gt_atTop 0).and (eventual_nonzero_sandwich hx hy nx ny)).exists

end StressTensor.ParityBridge
end
