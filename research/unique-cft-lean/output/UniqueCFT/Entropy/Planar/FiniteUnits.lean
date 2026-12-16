module

public import UniqueCFT.Analysis.MatrixUnitSystem
public import UniqueCFT.Entropy.WordFactor
public import UniqueCFT.Entropy.WordVector
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# From finite systems of operators to matrix factors

The simultaneous approximation on finitely many vectors applies to
an arbitrary star subalgebra. For a finite-dimensional algebra its image
in the space of functions with the pointwise topology is closed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ A] :
    (A : Set (H →L[ℂ] H)).centralizer.centralizer = A := by
  classical
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro z hz
  let T : A →ₗ[ℂ] (H → H) :=
    { toFun := fun a x => a.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨d, _, hp, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (p : Finset H × ℕ) : ∃ a : A, ∀ x ∈ p.1, dist (z x) (T a x) < d p.2 := by
    obtain ⟨a, ha, hv⟩ := Amplification.exists_close hz (fun x : p.1 => x.val) (hp p.2)
    exact ⟨⟨a, ha⟩, fun x hx => (hv ⟨x, hx⟩).1⟩
  choose a ha using h
  have ht : Tendsto (fun p => T (a p)) atTop (𝓝 (fun x => z x)) := by
    refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hd.eventually_lt_const hε)
    filter_upwards [eventually_ge_atTop (({x} : Finset H), n)] with p hpx
    rw [dist_comm]
    exact (ha p x (hpx.1 (Finset.mem_singleton_self x))).trans (hn p.2 hpx.2)
  obtain ⟨b, hb⟩ := T.range.isClosed_of_finiteDimensional.mem_of_tendsto ht
    (.of_forall fun p => ⟨a p, rfl⟩)
  have he : b.val = z := ContinuousLinearMap.ext fun x => congrFun hb x
  exact he ▸ b.property

theorem factor_of_units [Nontrivial H] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {S : VonNeumannAlgebra H} (u : I → I → H →L[ℂ] H)
    (hm : ∀ i j, u i j ∈ S) (hs : ∀ i j, star (u i j) = u j i)
    (hp : ∀ i j k l, u i j * u k l = if j = k then u i l else 0)
    (hu : ∑ i, u i i = 1) :
    ∃ F : VonNeumannAlgebra H, F ≤ S ∧ Factor F ∧ ∀ i j, u i j ∈ F := by
  let e : UniqueCFT.Analysis.MatrixUnitSystem I (H →L[ℂ] H) := ⟨u, hs, hp, hu⟩
  let F : VonNeumannAlgebra H :=
    { toStarSubalgebra := e.algebra
      centralizer_centralizer' := finite_bicommutant e.algebra }
  refine ⟨F, (e.algebra_le_iff S.toStarSubalgebra).mpr hm, ?_, e.entry_mem⟩
  let r := Matrix.reindexStarAlgEquiv ℂ ℂ (Fintype.equivFin I).symm
  let i : I := Classical.arbitrary I
  exact ⟨Fintype.card I, Fintype.card_ne_zero, ⟨r.trans (e.equiv i (e.diagonal_ne_zero i))⟩⟩

end UniqueCFT.Entropy.Planar
end
