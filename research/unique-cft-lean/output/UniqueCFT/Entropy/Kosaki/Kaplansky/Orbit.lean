module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.StarSubalgebra

/-! Finite real Hilbert-space orbits.
The entries of the orbit projection lie in the commutant. Applying
the resulting identity to a finite family avoids all separability
assumptions in simultaneous approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

abbrev Space (ι H : Type*) := PiLp 2 (fun _ : ι => H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]

def diag (ι : Type*) [Fintype ι] (a : H →L[ℝ] H) : Space ι H →L[ℝ] Space ι H :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => a.comp (PiLp.proj 2 (fun _ : ι => H) i))

theorem diag_apply (a : H →L[ℝ] H) (x : Space ι H) (i : ι) :
    diag ι a x i = a (x i) := rfl

section Entry
variable [DecidableEq ι]

def put (i : ι) : H →L[ℝ] Space ι H :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ => H) i)

omit [Fintype ι] in
theorem put_apply (i : ι) (x : H) (j : ι) : put i x j = if j = i then x else 0 :=
  PiLp.single_apply 2 H i x j

theorem diag_put (a : H →L[ℝ] H) (i : ι) (x : H) :
    diag ι a (put i x) = put i (a x) := by
  apply PiLp.ext
  intro j
  rw [diag_apply, put_apply, put_apply]
  split <;> simp

theorem decompose (x : Space ι H) : x = ∑ i, put i (x i) := by
  apply PiLp.ext
  intro j
  change x j = (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => H) j) (∑ i, put i (x i))
  rw [map_sum]
  change x j = ∑ i, put i (x i) j
  simp [put_apply]

def entry (V : Space ι H →L[ℝ] Space ι H) (i j : ι) : H →L[ℝ] H :=
  (PiLp.proj 2 (fun _ : ι => H) i).comp (V.comp (put j))

theorem left (V : Space ι H →L[ℝ] Space ι H) (a : H →L[ℝ] H) (i j : ι) :
    entry (diag ι a * V) i j = a * entry V i j := rfl

theorem right (V : Space ι H →L[ℝ] Space ι H) (a : H →L[ℝ] H) (i j : ι) :
    entry (V * diag ι a) i j = entry V i j * a := by
  apply ContinuousLinearMap.ext
  intro x
  change V (diag ι a (put j x)) i = V (put j (a x)) i
  rw [diag_put]

theorem entry_ext {V W : Space ι H →L[ℝ] Space ι H} (h : ∀ i j, entry V i j = entry W i j) :
    V = W := by
  apply ContinuousLinearMap.ext
  intro x
  rw [decompose x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact PiLp.ext (fun i => DFunLike.congr_fun (h i j) (x j))

end Entry

theorem lift_commutation {S : Set (H →L[ℝ] H)} {z : H →L[ℝ] H}
    (hz : z ∈ S.centralizer.centralizer) {V : Space ι H →L[ℝ] Space ι H}
    (hv : ∀ a ∈ S, V * diag ι a = diag ι a * V) :
    V * diag ι z = diag ι z * V := by
  classical
  apply entry_ext
  intro i j
  rw [right, left]
  apply hz
  intro a ha
  rw [← left, ← right, hv a ha]

variable [CompleteSpace H] {S : StarSubalgebra ℝ (H →L[ℝ] H)} {z : H →L[ℝ] H}

def orbitMap (S : StarSubalgebra ℝ (H →L[ℝ] H)) (v : Space ι H) : S →ₗ[ℝ] Space ι H where
  toFun a := diag ι a.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem preserve {a : H →L[ℝ] H} (ha : a ∈ S) (v : Space ι H) :
    Set.MapsTo (diag ι a) ((orbitMap S v).range.topologicalClosure : Set (Space ι H))
      (orbitMap S v).range.topologicalClosure := by
  have he : Set.MapsTo (diag ι a) ((orbitMap S v).range : Set (Space ι H)) (orbitMap S v).range := by
    rintro x ⟨b, rfl⟩
    exact ⟨⟨a * b.val, mul_mem ha b.property⟩, rfl⟩
  exact he.closure (diag ι a).continuous

theorem adjoint_pair (a : H →L[ℝ] H) (u v : Space ι H) :
    inner ℝ (diag ι (star a) u) v = inner ℝ u (diag ι a v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.adjoint_inner_left a (v i) (u i)

theorem orbit_closed (hz : z ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer) (v : Space ι H) :
    diag ι z v ∈ (orbitMap S v).range.topologicalClosure := by
  let K := (orbitMap S v).range.topologicalClosure
  have hclosed : IsClosed (K : Set (Space ι H)) := Submodule.isClosed_topologicalClosure _
  have hcomplete : CompleteSpace K := hclosed.completeSpace_coe
  have hv : v ∈ K := (orbitMap S v).range.le_topologicalClosure ⟨1, rfl⟩
  have hc : K.starProjection * diag ι z = diag ι z * K.starProjection := by
    apply lift_commutation hz
    intro a ha
    apply ContinuousLinearMap.ext
    intro x
    apply Submodule.eq_starProjection_of_mem_orthogonal (preserve ha v (K.starProjection_apply_mem x))
    change diag ι a x - diag ι a (K.starProjection x) ∈ Kᗮ
    rw [← map_sub]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    rw [← adjoint_pair]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (preserve (star_mem ha) v hu)
  apply (Submodule.starProjection_eq_self_iff (K := K)).mp
  rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hv]

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
