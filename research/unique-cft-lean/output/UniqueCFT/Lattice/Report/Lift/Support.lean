module

public import UniqueCFT.Lattice.Report.Lift.Realized
public import UniqueCFT.Lattice.Report.Radial.Initial
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import NonzeroQFT.Magnetization

/-! A local field kernel is exactly supported on the corresponding
finite spin window at each positive mesh. No exceptional choice of
a representative on a lattice configuration is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open Coupling
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} {A : Type} [Fintype A] {K : Kernel A}
    {r R : ℝ} {X Y : TemperedField}

theorem Local.measurable (h : Local K r) (b : A) :
    Measurable (fun ω => (K ω).mass b) := (h b).mono (localField_le _) le_rfl

theorem Local.mono (h : Local K r) (hr : r ≤ R) : Local K R :=
  fun b => (h b).mono (localField_mono (Metric.ball_subset_ball hr)) le_rfl

theorem Local.eq (h : Local K r) (he : ∀ f : RealTest, HasCompactSupport ⇑f →
    tsupport ⇑f ⊆ Metric.ball 0 r → X f = Y f) : K X = K Y := by
  let Z : Bool → TemperedField := fun i => if i then X else Y
  let _ : MeasurableSpace Bool := ⊥
  have hz : @Measurable Bool TemperedField ⊥ (localField (Metric.ball 0 r)) Z := by
    apply measurable_localField
    intro f hf hV
    have hc : (fun i => Z i f) = fun _ => Y f :=
      funext fun i => by cases i; rfl; exact he f hf hV
    rw [hc]
    exact measurable_const
  ext b
  obtain ⟨_,hc⟩ := eq_const_of_measurable_bot ((h b).comp hz)
  exact (congrFun hc true).trans (congrFun hc false).symm

theorem Local.supported {F : Sensor A} (h : Local F.read r) (hr : 0 < r)
    (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (ha : 0 < a) :
    F.Supported ν p a (Annulus.core r a) := by
  intro σ τ he
  apply h.eq
  intro f _ hf
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f =
    (normalization ν p a)⁻¹ * rawMagnetization a τ f
  have hraw (ρ : SpinConfiguration) : rawMagnetization a ρ f =
      ∑' x, a ^ 3 * spinValue ρ x * f (latticePoint a x) :=
    rawMagnetization_apply_eq_tsum ha ρ f
  rw [hraw,hraw]
  apply congrArg ((normalization ν p a)⁻¹ * ·)
  apply tsum_congr
  intro x
  by_cases hx : x ∈ Annulus.core r a
  · simp only [spinValue,he x hx]
  have hn : latticePoint a x ∉ tsupport ⇑f := by
    intro hx'
    apply hx
    rw [Annulus.mem_core_iff ha hr]
    simpa only [Metric.mem_ball,dist_zero_right] using
      (show dist (latticePoint a x) 0 ≤ r from (Metric.mem_ball.mp (hf hx')).le)
  simp only [image_eq_zero_of_notMem_tsupport hn,mul_zero]

def Matches (W : Allowed P s) (K : Kernel P.menu.A) : Prop :=
  ∀ σ, (W.copies 0).kernel σ = K (normalizedMagnetization ν p (s:ℝ)⁻¹ σ)

variable {W : Allowed P s} {F : Kernel P.menu.A}

theorem Matches.copies (h : Matches W F) (σ : SpinConfiguration) (i : Site) :
    (W.copies i).kernel σ =
      F (shift (latticePoint 1 i) (normalizedMagnetization ν p (s:ℝ)⁻¹ σ)) := by
  have ht := h (fun j => σ (j+s • i))
  rw [Radial.move_field ν p W.pos] at ht
  simp only [Allowed.copies,Instrument.copies,Instrument.move,smul_zero,add_zero] at ht
  exact ht

theorem Matches.record (h : Matches W F) (σ : SpinConfiguration)
    (S : Finset Site) (x : Site → P.menu.A) :
    Instrument.likelihood W.copies S x σ =
      Lift.record F S x (normalizedMagnetization ν p (s:ℝ)⁻¹ σ) :=
  Finset.prod_congr rfl fun j _ => congrArg (fun l : Law P.menu.A => l.mass (x j)) (h.copies σ j)

theorem Matches.product (h : Matches W F) (σ : SpinConfiguration) (n : ℕ) :
    (Response.Block.entries W.copies n).kernel σ =
      Lift.product F n (normalizedMagnetization ν p (s:ℝ)⁻¹ σ) :=
  congrArg Law.array (funext fun i : Response.Block.Index n => h.copies σ i.val)

end UniqueCFT.Report.Lift
end
