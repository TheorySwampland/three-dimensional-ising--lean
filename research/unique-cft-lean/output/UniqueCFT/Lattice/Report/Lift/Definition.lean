module

public import UniqueCFT.Field.Coupling.Shift
public import UniqueCFT.Lattice.Report.FineSupport
public import UniqueCFT.Lattice.Report.Speed.Measured
public import UniqueCFT.Limit.Orbit

/-! A finite letter rule in the continuum field. The test for cell
i is translated by the positive lattice offset. The dilation first
returns a sample in coarse units to its fine magnetic normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {A : Type} [Fintype A]

abbrev Kernel (A : Type) [Fintype A] := TemperedField → Law A

def fine (n : ℕ) (hn : 0 < n) (Δ : ℝ) (X : TemperedField) : TemperedField :=
  (n:ℝ)^(3-Δ) • X.comp (dilateTest n (Nat.cast_pos.mpr hn))

def product (K : Kernel A) (n : ℕ) (X : TemperedField) : Law (Table n A) :=
  Law.array (fun i : Index n => K (Coupling.shift (latticePoint 1 i.val) X))

def gain (p : NormalizationTest) (μ : FieldLaw) (n : ℕ) (H : A → ℝ) (K : Kernel A) : ℝ :=
  (Real.sqrt (∫ X, (product K n X).mean (fun x => (U n p.test H x)^2) ∂μ.toMeasure))⁻¹

def update (P : Protocol ν p) (i : P.menu.I) (μ : FieldLaw) (n : ℕ) (hn : 0 < n)
    (Δ : ℝ) (K : Kernel P.menu.A) (X : TemperedField) : Law P.menu.A :=
  (product K n (fine n hn Δ X)).bind ((P.menu.rule i).block n
    (gain p μ n P.menu.mark K) P.menu.mark)

def record (K : Kernel A) (S : Finset Site) (x : Site → A) (X : TemperedField) : ℝ :=
  ∏ i ∈ S, (K (Coupling.shift (latticePoint 1 i) X)).mass (x i)

def Local (K : Kernel A) (r : ℝ) : Prop :=
  ∀ b, Measurable[Coupling.localField (Metric.ball 0 r)]
    (fun X : TemperedField => (K X).mass b)

def Floor (K : Kernel A) (m : ℝ) : Prop := ∀ X b, m ≤ (K X).mass b

def Parity (K : Kernel A) (φ : A → A) : Prop :=
  ∀ X b, (K (-X)).mass (φ b) = (K X).mass b

end UniqueCFT.Report.Lift
end
