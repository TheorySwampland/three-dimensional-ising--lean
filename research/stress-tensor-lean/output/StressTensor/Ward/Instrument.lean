module

public import StressTensor.Ward.Expansion
public import StressTensor.Ward.Polynomial
public import StressTensor.Affine.Offset

/-! A grid observation with the prescribed detector strength and all
magnetic legs in physical units. The source is independent of the grid
offset and hence is unchanged by averaging over all offsets. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology BigOperators

variable {m : ℕ} (ν : CriticalState) (D : Finset Site) (s : ℕ) (o : Site)
    (z : ℝ → NormalizationFactor) (a : ℝ) (f : Fin m → RealTest)

def experiment : Experiment where
  D := D
  b := Affine.strength ν s
  Index := Affine.Label D s o
  label := Affine.label D s o
  center := Affine.center D s o
  F := polynomial (fun i => probe D (Affine.strength ν s) z a (f i)) Finset.univ

theorem valid_experiment (hs : 0 < s) (hc : Covers D a f) :
    Valid (experiment ν D s o z a f) z a f :=
  ⟨hc, fun x _ => (Affine.strength_pos ν s hs x).ne', polynomial_wick _ _⟩

def averaged (U : Site → Variation) : ℝ :=
  𝔼 e : Affine.Offset s, (experiment ν D s e.val z a f).based ν U

theorem averaged_add (hs : 0 < s) (hc : Covers D a f) (U V : Site → Variation) :
    averaged ν D s z a f (U + V) =
      averaged ν D s z a f U + averaged ν D s z a f V := by
  simp only [averaged, Experiment.based, Experiment.total, Function.comp_apply, Pi.add_apply,
    Experiment.pairing_add _ ν (valid_experiment ν D s _ z a f hs hc),
    Finset.sum_add_distrib, Finset.expect_add_distrib]

theorem averaged_displacement (hs : 0 < s) (ha : 0 < a) (hc : Covers D a f)
    (w : ℝ) (v : Fin 3 → RealTest) :
    averaged ν D s z a f (fun _ => deformation a w v) = sourceMoment ν z w a v f := by
  have hcard : Fintype.card (Affine.Offset s) = s^3 :=
    (Fintype.card_coe _).trans (UniqueCFT.Report.Response.Block.cell_card s)
  have he (e : Affine.Offset s) :
      (experiment ν D s e.val z a f).based ν (fun _ => deformation a w v) =
        sourceMoment ν z w a v f :=
    Experiment.displacement _ ν ha (valid_experiment ν D s e.val z a f hs hc) w v
  simp only [averaged, he, Fintype.expect_eq_sum_div_card, Finset.sum_const, Finset.card_univ,
    hcard, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

end StressTensor.Ward
end
