module

public import UniqueCFT.Entropy.WordStrong
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simultaneous recovery on finitely many vectors

Apply the two-vector graph theorem to the diagonal representation on a
finite direct sum. Commutation there is checked on each matrix entry.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

abbrev Space (ι H : Type*) := PiLp 2 (fun _ : ι => H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι]

def diag (ι : Type*) [Fintype ι] (a : H →L[ℂ] H) : Space ι H →L[ℂ] Space ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => a.comp (PiLp.proj 2 (fun _ : ι => H) i))

theorem diag_apply (a : H →L[ℂ] H) (x : Space ι H) (i : ι) :
    diag ι a x i = a (x i) := rfl

section Entry
variable [DecidableEq ι]

def put (i : ι) : H →L[ℂ] Space ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ => H) i)

omit [Fintype ι] in
theorem put_apply (i : ι) (x : H) (j : ι) : put i x j = if j = i then x else 0 :=
  PiLp.single_apply 2 H i x j

theorem diag_put (a : H →L[ℂ] H) (i : ι) (x : H) :
    diag ι a (put i x) = put i (a x) := by
  apply PiLp.ext
  intro j
  rw [diag_apply, put_apply, put_apply]
  split <;> simp

theorem decompose (x : Space ι H) : x = ∑ i, put i (x i) := by
  apply PiLp.ext
  intro j
  change x j = (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => H) j) (∑ i, put i (x i))
  rw [map_sum]
  change x j = ∑ i, put i (x i) j
  simp [put_apply]

def entry (V : Space ι H →L[ℂ] Space ι H) (i j : ι) : H →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : ι => H) i).comp (V.comp (put j))

theorem left (V : Space ι H →L[ℂ] Space ι H) (a : H →L[ℂ] H) (i j : ι) :
    entry (diag ι a * V) i j = a * entry V i j := rfl

theorem right (V : Space ι H →L[ℂ] Space ι H) (a : H →L[ℂ] H) (i j : ι) :
    entry (V * diag ι a) i j = entry V i j * a := by
  apply ContinuousLinearMap.ext
  intro x
  change V (diag ι a (put j x)) i = V (put j (a x)) i
  rw [diag_put]

theorem entry_ext {V W : Space ι H →L[ℂ] Space ι H} (h : ∀ i j, entry V i j = entry W i j) :
    V = W := by
  apply ContinuousLinearMap.ext
  intro x
  rw [decompose x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact PiLp.ext (fun i => DFunLike.congr_fun (h i j) (x j))

end Entry

variable [CompleteSpace H] {S : StarSubalgebra ℂ (H →L[ℂ] H)} {z : H →L[ℂ] H}

theorem diag_star (ι : Type*) [Fintype ι] (a : H →L[ℂ] H) :
    diag ι (star a) = star (diag ι a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (diag ι a), ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.adjoint_inner_left a (y i) (x i)

def diagonal (ι : Type*) [Fintype ι] (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (Space ι H →L[ℂ] Space ι H) where
  carrier := {T | ∃ a ∈ S, diag ι a = T}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, add_mem ha hb, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, mul_mem ha hb, rfl⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, star_mem ha, diag_star _ _⟩
  algebraMap_mem' c := ⟨_, S.algebraMap_mem c, rfl⟩

theorem diag_bicommutant (ι : Type*) [Fintype ι]
    (hz : z ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer) :
    diag ι z ∈ (diagonal ι S : Set (Space ι H →L[ℂ] Space ι H)).centralizer.centralizer := by
  classical
  intro V hV
  apply entry_ext
  intro i j
  rw [right, left]
  apply hz
  intro a ha
  rw [← left, ← right, hV _ ⟨a, ha, rfl⟩]

theorem exists_close (hz : z ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer)
    (x : ι → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ S, ∀ i, dist (z (x i)) (a (x i)) < ε ∧
      dist ((star z) (x i)) ((star a) (x i)) < ε := by
  let v : Space ι H := WithLp.toLp 2 x
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := Double.exists_graph (diag_bicommutant ι hz) v hε
  refine ⟨a, ha, fun i => ⟨?_, ?_⟩⟩
  · exact (PiLp.dist_apply_le (diag ι z v) (diag ι a v) i).trans_lt
      ((WithLp.dist_fst_le _ _).trans_lt he)
  · have hu : dist (star (diag ι z) v) (star (diag ι a) v) < ε :=
      (WithLp.dist_snd_le _ _).trans_lt he
    rw [← diag_star, ← diag_star] at hu
    exact (PiLp.dist_apply_le _ _ i).trans_lt hu

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
