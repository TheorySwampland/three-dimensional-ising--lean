module

public import StressTensor.Affine.Translation.Uncentered
import UniqueCFT.Limit.Unit

/-! For each positive real mesh the sets of offsets, labels and masks
are finite. A maximizing moving choice promotes a subsequential criterion
to a uniform bound tending to zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Contact (coarseSide_pos physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {R h : ℝ} {m : ℕ} {f : Fin m → RealTest} {U : ℝ → Site → Ward.Variation}

def Along (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R h : ℝ) (U : ℝ → Site → Ward.Variation) : Prop :=
  ∀ a : ℕ → ℝ, IsVanishingMesh a → ∀ (o : ∀ n, Offset (width h (a n)))
      (j : ∀ n, Label (physicalBox R (a n)) (width h (a n)) (o n).val)
      (A : ∀ n, Active R h (a n) (o n).val),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto
      ((fun n => rawPair ν z f R h (a n) (o n).val (A n)
        (U (a n) (center (physicalBox R (a n)) (width h (a n)) (o n).val (j n)))) ∘ φ)
      atTop (𝓝 0)

theorem Along.small (ha : Along ν z f R h U) : Small ν z f R h U := by
  let I := fun a : ℝ => Σ o : Offset (width h a),
    Label (physicalBox R a) (width h a) o.val × Active R h a o.val
  let T := fun (a : ℝ) (i : I a) => rawPair ν z f R h a i.1.val i.2.2
    (U a (center (physicalBox R a) (width h a) i.1.val i.2.1))
  have he (a : ℝ) : ∃ i : I a, ∀ j : I a, |T a j| ≤ |T a i| := by
    obtain ⟨o⟩ := Exchange.offset_nonempty (coarseSide_pos h a⁻¹)
    let i : I a := ⟨o, origin _ _ _, ∅⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k : I a => |T a k|)
      ⟨i,Finset.mem_univ _⟩
    exact ⟨j,fun k => hj k (Finset.mem_univ _)⟩
  choose i hi using he
  refine ⟨fun a => |T a (i a)|,?_,.of_forall (fun a o j A => hi a ⟨o,j,A⟩)⟩
  suffices hT : Tendsto (fun a => T a (i a)) (𝓝[>] 0) (𝓝 0) by
    simpa only [abs_zero] using hT.abs
  apply UniqueCFT.tendsto_of_vanishing_mesh
  intro a hm
  apply tendsto_of_subseq_tendsto
  intro s hs
  have hm' : IsVanishingMesh (a ∘ s) := ⟨fun n => hm.1 (s n),hm.2.comp hs⟩
  obtain ⟨φ,_,hφ⟩ := ha (a ∘ s) hm' (fun n => (i (a (s n))).1)
    (fun n => (i (a (s n))).2.1) (fun n => (i (a (s n))).2.2)
  exact ⟨φ,hφ⟩

end StressTensor.Affine.Translation
end
