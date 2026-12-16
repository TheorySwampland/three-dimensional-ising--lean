module

public import UniqueCFT.Lattice.Strip.Window.Prediction
public import UniqueCFT.Lattice.Strip.Window.ScalarLimit

/-! Strong convergence of the local resampling operators on a common
probability space. The two probabilistic inputs are convergence in
measure of the bounded density correction and the germ projection
limit for spins off the updated patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Transfer

namespace Update

variable {A B W U I R : ℕ → Type*}
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, Fintype (R n)] [∀ n, Fintype (W n)] [∀ n, Fintype (U n)]
    [∀ n, DecidableEq (W n)] [∀ n, DecidableEq (R n)]
    [∀ n, MeasurableSpace (R n)] [∀ n, MeasurableSpace (U n)]
    [∀ n, MeasurableSingletonClass (R n)] [∀ n, MeasurableSingletonClass (U n)]
    {T : ∀ n, A n → B n → ℝ} {v : ∀ n, FiberSpace (W n) (U n)}
    (e : ∀ n, W n ≃ I n × R n) (p : ∀ n, R n → I n → ℝ)
    (C : ∀ n, VacuumChart (T n) (v n)) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (D : ∀ n, Draw μ (T n))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {M : E →L[ℝ] E} {K : ℝ} {g : α → ℝ} {x : E} {f : ∀ n, A n → B n → ℝ}

def factor (n : ℕ) (ω : α) :=
  correction (e n) (p n) (C n) ((D n).left ω) ((D n).right ω)

theorem resample_tendsto
    (hp : ∀ n d i, 0 ≤ p n d i) (hs : ∀ n d, ∑ i, p n d i = 1)
    (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |factor e p C D n ω| ≤ K)
    (ht : TendstoInMeasure μ (factor e p C D) atTop g)
    (hg : GermLimit J P (fun n => retainedSpace (e n) (C n) (D n)))
    (hM : ∀ a, J (M a) =ᵐ[μ] fun ω => g ω * J a ω)
    (hf : Tendsto (fun n => (D n).lift (f n)) atTop (𝓝 (J x))) :
    Tendsto (fun n => (D n).lift (scalar (C n) (conditional (e n) (p n)).matrix (f n)))
      atTop (𝓝 (J (M (P.starProjection (M x))))) := by
  have hm (n) : AEStronglyMeasurable (factor e p C D n) μ :=
    ((D n).measurable (correction (e n) (p n) (C n))).aestronglyMeasurable
  let F (n) (a : A n) (b : B n) := correction (e n) (p n) (C n) a b * f n a b
  have hw (n) : (D n).lift (F n) =ᵐ[μ]
      fun ω => factor e p C D n ω * (D n).lift (f n) ω := by
    filter_upwards [(D n).lift_ae (F n), (D n).lift_ae (f n)] with ω h₁ h₂
    rw [h₁, h₂]
    rfl
  have hu := l2_mul_of_measure hK hm hb hf hw ht (hM x)
  exact l2_mul_of_measure hK hm hb (hg hu)
    (fun n => resample_lift _ _ _ _ (hp n) (hs n) (f n)) ht (hM _)

end Update

end UniqueCFT.StripWindow
end
