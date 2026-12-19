module

public import StressTensor.IsingIII.Assembly.Ordered
import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Glue.Time
import UniqueCFT.Conformal.WardTime
import StressTensor.Sampling

/-! Separated lattice readings in any order, including equal times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField JointDistribution WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label IsContinuation SeparatedKernel orderedLabels wickFactor)
open UniqueCFT
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {J : JointField 2 (GNS.space R) Label} {W : JointDistribution 2 Label}
    {K : SeparatedKernel Label} {k m n : ℕ}

#check @ordered_reading
#check @OPE.Buffered.Tube.sort_time
#check @UniqueCFT.exists_time_separating_curve
#check @separated_iff

/-- Any continuation on the original labels recovers the mixed lattice
readings on the entire separated locus, for every interleaving. -/
theorem separated_reading (hL : LatticeWitness ν z μ Δ ℓ T C)
    (hF : FieldWitness R Δ T C J W) (hK : IsContinuation W K)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)
    (x : Config 2 k) (y : Config 2 m) (hs : IsSeparated x y) :
    K n (orderedLabels i j e) (fun u => Sum.elim x y (e u)) =
      (∏ v, wickFactor (i v) (j v)) *
      (T.kernel k m x y (fun v => Matrix.single (i v) (j v) 1) : ℂ) := by
  let X : Config 2 n := fun u => Sum.elim x y (e u)
  let split (Y : Config 2 n) : Config 2 k × Config 2 m :=
    (fun v => Y (e.symm (.inl v)), fun v => Y (e.symm (.inr v)))
  have hx : Function.Injective X :=
    (Sum.elim_injective.mpr (separated_iff.mp hs)).comp e.injective
  have hsplit : split X = (x, y) := by
    ext <;> simp [split, X]
  have merge (Y : Config 2 n) : Sum.elim (split Y).1 (split Y).2 = Y ∘ e.symm := by
    funext v
    cases v <;> rfl
  have sep {Y : Config 2 n} (hi : Function.Injective Y) :
      IsSeparated (split Y).1 (split Y).2 := by
    apply separated_iff.mpr
    apply Sum.elim_injective.mp
    rw [merge]
    exact hi.comp e.symm.injective
  let P : Fin k → Tensor := fun v => Matrix.single (i v) (j v) 1
  let w := ∏ v, wickFactor (i v) (j v)
  obtain ⟨γ, hγ, htime⟩ := UniqueCFT.exists_time_separating_curve X
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (γ t) :=
    htime.mono fun _ ht _ _ he => ht (congrFun he 0)
  have hc : Continuous split := by unfold split; fun_prop
  have hp : Tendsto (split ∘ γ) (𝓝[>] 0)
      (𝓝[{q | IsSeparated q.1 q.2}] (x, y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hi.mono fun _ h => sep h⟩
    rw [← hsplit]
    exact (hc.tendsto X).comp hγ
  have ht := ((hL.stress.smooth k m P).continuousOn (x, y) hs).tendsto.comp hp
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hK.analytic n (orderedLabels i j e) X hx).continuousAt.tendsto.comp hγ)
    (tendsto_const_nhds (x := w) |>.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)) ?_
  filter_upwards [htime, hi] with t ht' hi'
  obtain ⟨π, hπ⟩ := OPE.Buffered.Tube.sort_time (γ t) ht'
  have he : (fun u => Sum.elim (split (γ t)).1 (split (γ t)).2 (π.trans e u)) = γ t ∘ π := by
    funext u
    rw [merge]
    simp
  have hm : StrictMono fun u => Sum.elim (split (γ t)).1 (split (γ t)).2 (π.trans e u) 0 := by
    simpa only [merge, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] using hπ
  have hr := ordered_reading hL hF hK i j (π.trans e) _ _ (sep hi') hm
  rw [he] at hr
  exact (hK.permutation n (orderedLabels i j e) (γ t) hi' π).symm.trans hr

#check @separated_reading
#print axioms separated_reading

end StressTensor.IsingIII.Assembly
end
