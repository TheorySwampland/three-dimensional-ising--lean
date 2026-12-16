module

public import UniqueCFT.Entropy.WordAlgebra
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Double-commutant density on two vectors

The projection onto the closed orbit of a pair commutes with every
diagonal operator from the algebra. Its four coordinate maps are
therefore in the commutant. This gives simultaneous approximation on
the two vectors directly from the concrete double-commutant definition.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

abbrev Space (H : Type*) := WithLp 2 (H × H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def pair (x y : H) : Space H := WithLp.toLp 2 (x, y)

def proj : Bool → Space H →L[ℂ] H
  | true => WithLp.fstL 2 ℂ H H
  | false => WithLp.sndL 2 ℂ H H

def put : Bool → H →L[ℂ] Space H
  | true => (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ H H)
  | false => (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ H H)

def diag (a : H →L[ℂ] H) : Space H →L[ℂ] Space H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((a.prodMap a).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap)

theorem diag_apply (a : H →L[ℂ] H) (x : Space H) :
    diag a x = pair (a x.fst) (a x.snd) := rfl

theorem proj_diag (a : H →L[ℂ] H) (i : Bool) (x : Space H) :
    proj i (diag a x) = a (proj i x) := by cases i <;> rfl

theorem diag_put (a : H →L[ℂ] H) (i : Bool) (x : H) :
    diag a (put i x) = put i (a x) := by
  apply WithLp.ofLp_injective 2
  cases i
  · change (a 0, a x) = (0, a x)
    rw [map_zero]
  · change (a x, a 0) = (a x, 0)
    rw [map_zero]

theorem decompose (x : Space H) : x = put true x.fst + put false x.snd := by
  apply WithLp.ofLp_injective 2
  change (x.fst, x.snd) = (x.fst + 0, 0 + x.snd)
  rw [add_zero, zero_add]

def entry (V : Space H →L[ℂ] Space H) (i j : Bool) : H →L[ℂ] H :=
  (proj i).comp (V.comp (put j))

theorem entry_left (V : Space H →L[ℂ] Space H) (a : H →L[ℂ] H) (i j : Bool) :
    entry (diag a * V) i j = a * entry V i j := by
  apply ContinuousLinearMap.ext
  exact fun x => proj_diag a i (V (put j x))

theorem entry_right (V : Space H →L[ℂ] Space H) (a : H →L[ℂ] H) (i j : Bool) :
    entry (V * diag a) i j = entry V i j * a := by
  apply ContinuousLinearMap.ext
  intro x
  change proj i (V (diag a (put j x))) = proj i (V (put j (a x)))
  rw [diag_put]

theorem entry_ext {V W : Space H →L[ℂ] Space H} (h : ∀ i j, entry V i j = entry W i j) :
    V = W := by
  have he (j : Bool) (x : H) : V (put j x) = W (put j x) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact DFunLike.congr_fun (h true j) x
    · exact DFunLike.congr_fun (h false j) x
  apply ContinuousLinearMap.ext
  intro x
  rw [decompose x, map_add, map_add, he, he]

theorem lift_commutation {S : Set (H →L[ℂ] H)} {z : H →L[ℂ] H}
    (hz : z ∈ S.centralizer.centralizer) {V : Space H →L[ℂ] Space H}
    (hv : ∀ a ∈ S, V * diag a = diag a * V) : V * diag z = diag z * V := by
  apply entry_ext
  intro i j
  rw [entry_right, entry_left]
  apply hz
  intro a ha
  rw [← entry_left, ← entry_right, hv a ha]

variable [CompleteSpace H] {S : StarSubalgebra ℂ (H →L[ℂ] H)} {z : H →L[ℂ] H}

def orbitMap (S : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Space H) : S →ₗ[ℂ] Space H where
  toFun a := diag a.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem preserve {a : H →L[ℂ] H} (ha : a ∈ S) (v : Space H) :
    Set.MapsTo (diag a) ((orbitMap S v).range.topologicalClosure : Set (Space H))
      (orbitMap S v).range.topologicalClosure := by
  have he : Set.MapsTo (diag a) ((orbitMap S v).range : Set (Space H)) (orbitMap S v).range := by
    rintro x ⟨b, rfl⟩
    exact ⟨⟨a * b.val, mul_mem ha b.property⟩, rfl⟩
  exact he.closure (diag a).continuous

theorem adjoint_pair (a : H →L[ℂ] H) (u v : Space H) :
    inner ℂ (diag (star a) u) v = inner ℂ u (diag a v) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (ContinuousLinearMap.adjoint_inner_left a v.fst u.fst)
    (ContinuousLinearMap.adjoint_inner_left a v.snd u.snd)

theorem orbit_closed (hz : z ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer) (v : Space H) :
    diag z v ∈ (orbitMap S v).range.topologicalClosure := by
  let K := (orbitMap S v).range.topologicalClosure
  have hclosed : IsClosed (K : Set (Space H)) := Submodule.isClosed_topologicalClosure _
  have hcomplete : CompleteSpace K := hclosed.completeSpace_coe
  have hv : v ∈ K := (orbitMap S v).range.le_topologicalClosure ⟨1, rfl⟩
  have hc : K.starProjection * diag z = diag z * K.starProjection := by
    apply lift_commutation hz
    intro a ha
    apply ContinuousLinearMap.ext
    intro x
    apply Submodule.eq_starProjection_of_mem_orthogonal (preserve ha v (K.starProjection_apply_mem x))
    change diag a x - diag a (K.starProjection x) ∈ Kᗮ
    rw [← map_sub]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    rw [← adjoint_pair]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (preserve (star_mem ha) v hu)
  apply (Submodule.starProjection_eq_self_iff (K := K)).mp
  rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hv]

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
