module

public import NonzeroQFT.AngularStripTrace
public import NonzeroQFT.RegularitySeparated
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Rotation induction at a fixed positive even order. Only the preceding even order is
used to control the endpoint clusters in a two-middle-insertion argument. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Set Function MeasureTheory Filter OsterwalderSchraderAxiom
open scoped Topology

/-- Pointwise plane-rotation symmetry, at one order, of a separated density. -/
def SeparatedKernelPlaneInvariant (K : CorrelationKernel) (n : ℕ) : Prop :=
  ∀ (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (x : Config 2 n), Injective x →
    K n (planeConfigRotation i j hij θ x) = K n x

/-- The local angular estimates needed at one order of the induction. -/
def GenericAngularStripsAt (K : CorrelationKernel) (n : ℕ) : Prop :=
  ∀ (i j : Fin 3) (hij : i ≠ j) (x : Config 2 n), GenericProjectedConfig i j x →
    LocalAngularStripEstimate fun t => (K n (planeConfigRotation i j hij t x) : ℂ)

theorem GenericAngularStripsAt.planeInvariant {K : CorrelationKernel} {n : ℕ}
    (hs : GenericAngularStripsAt K n) (hcont : ContinuousOn (K n) {x | Injective x})
    (hquarter : ∀ (i j : Fin 3) (hij : i ≠ j), ∀ᵐ x : Config 2 n ∂volume,
      K n (planeConfigRotation i j hij (Real.pi / 2) x) = K n x) :
    SeparatedKernelPlaneInvariant K n := by
  intro i j hij θ x hx
  let good := {y : Config 2 n | GenericProjectedConfig i j y ∧ Injective y}
  have ha : good ∈ ae (volume : Measure (Config 2 n)) :=
    inter_mem (ae_genericProjectedConfig n i j hij) (ae_injective_config n)
  apply density_planeRotation_invariant_of_orbit i j hij good (fun y hy => hy.2)
    (fun y _ => (Measure.dense_of_ae ha) y) _ hcont _ θ x hx
  · intro y hy
    apply (hs i j hij y hy.1).entire (T := 2*Real.pi) (by positivity)
    intro t
    simp only [planeConfigRotation, rotationConfigEquiv_apply, planeRotation,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · let R := planeConfigRotation (n := n) i j hij (Real.pi/2)
    apply eqOn_injective_config_of_ae_eq (f := K n ∘ R) (g := K n) _ hcont
      (ae_restrict_of_ae (hquarter i j hij))
    exact hcont.comp R.continuous.continuousOn (fun y hy =>
      (rotationPointEquiv _ (planeRotation_orthogonal hij (Real.pi/2))).injective.comp hy)

/-- Pointwise invariance of the unmasked kernel at all positive even orders suffices
for every sampled angular interpolation, including arbitrary target angles. -/
theorem hasAEAngularGrowth_of_planeInvariant {K H : CorrelationKernel}
    (heq : ∀ n, 0 < n → Even n → H n =ᵐ[volume] K n)
    (hi : ∀ k : ℕ, SeparatedKernelPlaneInvariant H (2*(k+1))) : HasAEAngularGrowth K := by
  apply hasAEAngularGrowth_of_conullRepresentative heq
  intro n hn he i j hij
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2*(k+1) := by
    obtain ⟨l, hl⟩ := he
    exact ⟨l-1, by omega⟩
  subst n
  filter_upwards [ae_injective_config (2*(k+1))] with x hx
  let c : ℂ := (H (2*(k+1)) x : ℝ)
  refine ⟨fun _ => c, ‖c‖, norm_nonneg _, differentiable_const _, fun t => ?_, fun z => ?_⟩
  · exact congrArg Complex.ofReal (hi k i j hij t x hx).symm
  · calc
      ‖c‖ ≤ ‖c‖ * (1 + |z.im|) := le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg z.im])
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- Relabeling the points commutes with every mollification radius and hence
with the law's canonical representative. -/
theorem mollifiedDensity_permute (μ : FieldLaw) {n : ℕ} (x : Config 2 n) (σ : Equiv.Perm (Fin n)) :
    mollifiedDensity μ n (x ∘ σ) = mollifiedDensity μ n x := by
  unfold mollifiedDensity
  congr 1
  funext r
  exact mixedMoment_permute μ (fun i => shiftProbe (x i) (unitBumpTest 0 r r.2)) σ

/-- Common real translations preserve the canonical representative at every configuration. -/
theorem mollifiedDensity_translate {μ : FieldLaw} (hT : TranslationInvariantMoments μ) {n : ℕ}
    (x : Config 2 n) (w : Point 2) :
    mollifiedDensity μ n (fun j => x j + w) = mollifiedDensity μ n x := by
  unfold mollifiedDensity
  congr 1
  funext r
  exact mollifiedMoment_translate hT x w r r.2

/-- The two-point base and the step from `2k` to `2k+2` supply the remaining
angular input on the canonical representative of the field law. -/
theorem IsProbeTangent.angularGrowth_of_insertion_induction
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hbase : SeparatedKernelPlaneInvariant (mollifiedDensity μ) 2)
    (hstep : ∀ k : ℕ, SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2*(k+1)) →
      GenericAngularStripsAt (mollifiedDensity μ) (2*(k+2))) :
    HasAEAngularGrowth (orderedMollifiedDensity μ) := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hd := hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  have hq (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
      ∀ᵐ x : Config 2 n ∂volume, mollifiedDensity μ n (planeConfigRotation i j hij (Real.pi/2) x) =
        mollifiedDensity μ n x := by
    have heq := orderedMollifiedDensity_ae_eq μ n
    filter_upwards [heq, (measurePreserving_planeConfigRotation i j hij (Real.pi/2)).quasiMeasurePreserving.ae heq,
      hd.ae_quarterTurn hconv ht.1.1 n i j hij] with x h₁ h₂ h₃ using h₂.symm.trans (h₃.trans h₁)
  apply hasAEAngularGrowth_of_planeInvariant (H := mollifiedDensity μ)
    (fun n _ _ => (orderedMollifiedDensity_ae_eq μ n).symm)
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih => exact (hstep k ih).planeInvariant (ht.continuousOn_mollifiedDensity_of_injective _) (hq _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
