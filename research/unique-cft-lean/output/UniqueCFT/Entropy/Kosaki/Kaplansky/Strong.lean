module

public import UniqueCFT.Entropy.Kosaki.Kaplansky.Orbit

/-! The simultaneous strong-star orbit on a real Hilbert space.
Each orthogonality test on an operator and its adjoint is a single
ordinary orbit test on a doubled finite family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {S : StarSubalgebra ℝ (H →L[ℝ] H)} {z : H →L[ℝ] H}

def graphMap (S : StarSubalgebra ℝ (H →L[ℝ] H)) (w : ι → H) : S →ₗ[ℝ] Space (ι ⊕ ι) H where
  toFun a := WithLp.toLp 2 (Sum.elim (a.val ∘ w) (fun i => star a.val (w i)))
  map_add' := by
    intro a b
    apply PiLp.ext
    rintro (i | i)
    · rfl
    · change star (a.val + b.val) (w i) = _
      rw [star_add]
      rfl
  map_smul' := by
    intro r a
    apply PiLp.ext
    rintro (i | i)
    · rfl
    · change star (r • a.val) (w i) = _
      rw [star_smul, star_trivial]
      rfl

def graph (w : ι → H) (a : H →L[ℝ] H) : Space (ι ⊕ ι) H :=
  WithLp.toLp 2 (Sum.elim (a ∘ w) (fun i => star a (w i)))

def probes (w : ι → H) (x : Space (ι ⊕ ι) H) : Space (ι ⊕ ι) H :=
  WithLp.toLp 2 (Sum.elim w (x ∘ Sum.inr))

def targets (w : ι → H) (x : Space (ι ⊕ ι) H) : Space (ι ⊕ ι) H :=
  WithLp.toLp 2 (Sum.elim (x ∘ Sum.inl) w)

theorem graph_inner (w : ι → H) (x : Space (ι ⊕ ι) H) (a : H →L[ℝ] H) :
    ⟪graph w a, x⟫ = ⟪diag _ a (probes w x), targets w x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪star a (w i), x (Sum.inr i)⟫ = ⟪a (x (Sum.inr i)), w i⟫
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm]

theorem graph_closed (hz : z ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer) (w : ι → H) :
    graph w z ∈ (graphMap S w).range.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro x hx
  rw [graph_inner]
  let T := (orbitMap S (probes w x)).range
  let Z := {v : Space (ι ⊕ ι) H | ⟪v,targets w x⟫ = 0}
  have hc : IsClosed Z := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have ht : (T : Set (Space (ι ⊕ ι) H)) ⊆ Z := by
    rintro _ ⟨a, rfl⟩
    change ⟪diag _ a.val (probes w x), targets w x⟫ = 0
    rw [← graph_inner]
    exact (Submodule.mem_orthogonal _ _).mp hx _ ⟨a, rfl⟩
  exact closure_minimal ht hc (orbit_closed hz (probes w x))

def Near (z a : H →L[ℝ] H) (v : H) (ε : ℝ) : Prop :=
  dist (z v) (a v) < ε ∧ dist (star z v) (star a v) < ε

theorem exists_close (hz : z ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer)
    (w : Finset H) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ S, ∀ v ∈ w, Near z a v ε := by
  let f : ↥w → H := Subtype.val
  obtain ⟨_, ⟨a, rfl⟩, he⟩ := Metric.mem_closure_iff.mp
    (show graph f z ∈ closure ((graphMap S f).range : Set (Space (↥w ⊕ ↥w) H)) from
      graph_closed hz f) ε hε
  refine ⟨a.val, a.property, fun v hv => ?_⟩
  have hh (i : ↥w ⊕ ↥w) := (PiLp.dist_apply_le _ _ i).trans_lt he
  exact ⟨hh (Sum.inl ⟨v,hv⟩), hh (Sum.inr ⟨v,hv⟩)⟩

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
