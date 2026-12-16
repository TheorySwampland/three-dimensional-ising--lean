module

public import UniqueCFT.Lattice.Curve.Region

/-! Replacing all gate regions by interiors. The original separations
remain valid away from the enlarged seam, including the comparisons
with complements and the far remainders. A second version also opens
the original conditioning region and its two free wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Narrow

variable {g : Gate} {P B U V S A : Set ℂ} {z : ℂ}

def opened (g : Gate) (B U V : Set ℂ) : Gate :=
  {g.inner with seam := g.boundary ∪ (frontier B ∪ frontier U ∪ frontier V)}

theorem Regions.opened (h : g.Regions) (B U V : Set ℂ) : (g.opened B U V).Regions :=
  ⟨h.inner.base,h.inner.piece,h.inner.hole,h.inner.wing,h.inner.keep,h.inner.guard,h.inner.cut⟩

theorem Regions.opened_seam (h : g.Regions) (hs : CurveCover g.seam)
    (hb : CurveCover (frontier B)) (hu : CurveCover (frontier U))
    (hv : CurveCover (frontier V)) : CurveCover (g.opened B U V).seam :=
  (h.boundary hs).union ((hb.union hu).union hv)

private theorem into (hz : z ∈ A) (hf : z ∉ frontier A) : z ∈ interior A :=
  by_contra fun h => hf ⟨subset_closure hz,h⟩

private theorem seam_sub (g : Gate) : g.seam ⊆ g.boundary :=
  subset_union_left.trans (subset_union_left.trans subset_union_left)

private theorem no_edge (h : z ∉ g.boundary) (i : Bool) : z ∉ g.edges i := by
  cases i
  · exact fun hz => h (.inr (.inl hz))
  exact fun hz => h (.inr (.inr hz))

private theorem within_edges (h : z ∉ g.boundary) (i : Bool) :
    (z ∈ g.wing i → z ∈ g.inner.wing i) ∧
    (z ∈ g.keep i → z ∈ g.inner.keep i) ∧
    (z ∈ g.guard i → z ∈ g.inner.guard i) ∧
    (z ∈ g.cut i → z ∈ g.inner.cut i) :=
  ⟨fun hz => into hz (fun hf => no_edge h i (.inl (.inl (.inl (.inl hf))))),
    fun hz => into hz (fun hf => no_edge h i (.inl (.inl (.inl (.inr hf))))),
    fun hz => into hz (fun hf => no_edge h i (.inl (.inl (.inr hf)))),
    fun hz => into hz (fun hf => no_edge h i (.inl (.inr hf)))⟩

private theorem into_hole (h : z ∉ g.boundary) (hz : z ∈ g.hole) : z ∈ g.inner.hole :=
  into hz (fun hf => h (.inl (.inl (.inr hf))))

private theorem into_joint (h : z ∉ g.boundary) (hz : z ∈ g.joint) : z ∈ g.inner.joint := by
  obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨k,hk,into hz
    (fun hf => h (.inl (.inr (mem_iUnion₂.mpr ⟨k,hk,hf⟩))))⟩

private theorem into_ends (h : z ∉ g.boundary) {i : Bool} (hz : z ∈ g.ends i) :
    z ∈ g.inner.ends i := by
  obtain ⟨k,hk,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨k,hk,into hz
    (fun hf => no_edge h i (.inr (mem_iUnion₂.mpr ⟨k,hk,hf⟩)))⟩

private theorem collect_sub {A : ℕ → Set ℂ} {n : ℕ} :
    collect (fun i => interior (A i)) n ⊆ collect A n :=
  iUnion₂_mono fun _ _ => interior_subset

theorem inner_joint_subset (g : Gate) : g.inner.joint ⊆ g.joint := collect_sub
theorem inner_ends_subset (g : Gate) (i : Bool) : g.inner.ends i ⊆ g.ends i := collect_sub

private theorem inner_restore_subset (g : Gate) (i : Bool) :
    g.inner.restore i ⊆ g.restore i :=
  union_subset_union interior_subset interior_subset

private theorem restrict_apart {A' B' : Set ℂ} (h : g.apart A B) (hs : g.boundary ⊆ S)
    (ha : ∀ z ∉ S, z ∈ A' → z ∈ A) (hb : ∀ z ∉ S, z ∈ B' → z ∈ B) :
    ({g.inner with seam := S} : Gate).apart A' B' := by
  intro x hx hx'
  obtain ⟨hr,hd⟩ := h x (ha x hx' hx) (fun he => hx' (hs (seam_sub g he)))
  exact ⟨hr,fun y hy hy' => hd y (hb y hy' hy) (fun he => hy' (hs (seam_sub g he)))⟩

private theorem restrict_sep {A' B' : Set ℂ} (h : g.separated A B) (hs : g.boundary ⊆ S)
    (ha : ∀ z ∉ S, z ∈ A' → z ∈ A) (hb : ∀ z ∉ S, z ∈ B' → z ∈ B) :
    ({g.inner with seam := S} : Gate).separated A' B' :=
  h.imp (fun hh => restrict_apart hh hs ha hb) fun hh => restrict_apart hh hs hb ha

private theorem Cuts.inner_on (h : g.Cuts P) (hs : g.boundary ⊆ S) :
    ({g.inner with seam := S} : Gate).Cuts P := by
  refine ⟨h.disjoint.mono interior_subset interior_subset,
    fun i => (h.central i).mono interior_subset g.inner_joint_subset,
    fun i => interior_subset.trans ((h.exterior i).trans (compl_subset_compl.mpr
      (union_subset_union (union_subset_union interior_subset interior_subset) g.inner_joint_subset))),
    h.guards.mono interior_subset interior_subset,fun i => interior_mono (h.cut_inside i),
    fun i => interior_mono (h.keep_inside i),?_,?_,?_,?_,
    h.central_free.mono_right g.inner_joint_subset,?_,
    h.ends.mono (g.inner_ends_subset false) (g.inner_ends_subset true),?_⟩
  · exact fun i => restrict_sep (h.guard_free i) hs (fun _ _ hx => interior_subset hx)
      (fun _ _ hx => union_subset_union interior_subset g.inner_joint_subset hx)
  · intro i
    refine restrict_sep (h.cut_free i) hs (fun _ _ hx => interior_subset hx) ?_
    intro z hz hu hv
    have he := within_edges (show z ∉ g.boundary from fun h => hz (hs h)) i
    exact hu (hv.imp he.2.2.1 he.1)
  · intro i
    apply restrict_sep (h.far_free i) hs
    · intro z hz hu
      have he := within_edges (show z ∉ g.boundary from fun h => hz (hs h)) i
      exact ⟨interior_subset hu.1,fun hk => hu.2 (he.2.1 hk)⟩
    intro z hz hu
    have he := within_edges (show z ∉ g.boundary from fun h => hz (hs h)) i
    rcases hu with (hu | hu) | hu
    · exact .inl (.inl ⟨interior_subset hu.1,fun hk => hu.2 (he.2.2.2 hk)⟩)
    · exact .inl (.inr (interior_subset hu))
    exact .inr (g.inner_joint_subset hu)
  · exact restrict_sep h.prior_free hs (fun _ _ h => h)
      (fun _ _ hx => union_subset_union (union_subset_union (inner_restore_subset g false)
        g.inner_joint_subset) (inner_restore_subset g true) hx)
  · intro i z hz
    by_cases he : z ∈ S
    · exact .inr he
    have hne : z ∉ g.boundary := fun hh => he (hs hh)
    exact .inl (into_ends hne ((h.pieces i (inner_restore_subset g i hz)).resolve_right
      fun hh => hne (seam_sub g hh)))
  intro k hk
  exact restrict_sep (h.groups k hk) hs
    (fun _ _ hx => union_subset_union (union_subset_union interior_subset interior_subset) interior_subset hx)
    (fun _ _ hx => union_subset_union (union_subset_union collect_sub collect_sub) collect_sub hx)

theorem Cuts.inner (h : g.Cuts P) : g.inner.Cuts P := h.inner_on Subset.rfl

theorem Cuts.opened (h : g.Cuts P) (B U V : Set ℂ) : (g.opened B U V).Cuts P :=
  h.inner_on subset_union_left

private theorem Opens.inner_on (h : g.Opens P B U V) (hs : g.boundary ⊆ S)
    {B' U' V' : Set ℂ} (hb : B' ⊆ B) (hu : U' ⊆ U) (hv : V' ⊆ V)
    (hh : g.inner.hole ⊆ B')
    (hb' : ∀ z ∉ S, z ∈ B → z ∈ B') (hu' : ∀ z ∉ S, z ∈ U → z ∈ U') :
    ({g.inner with seam := S} : Gate).Opens P B' U' V' := by
  refine ⟨h.prior.mono_right (union_subset_union (union_subset_union hu hb) hv),
    h.left.mono hu hb,h.right.mono hv hb,hh,?_,?_,?_,?_,?_⟩
  · refine restrict_sep h.deep hs (fun _ _ hx => interior_subset hx) ?_
    exact fun z hz hx hy => hx (hy.imp id (fun h => h.imp (hu' z hz) (hb' z hz)))
  · intro z hz
    by_cases he : z ∈ S
    · exact .inr he
    have hne : z ∉ g.boundary := fun hh => he (hs hh)
    exact .inl ((within_edges hne false).1 ((h.inlet (hu hz)).resolve_right
      fun h => hne (seam_sub g h)))
  · intro z hz
    by_cases he : z ∈ S
    · exact .inr he
    have hne : z ∉ g.boundary := fun hh => he (hs hh)
    exact .inl ((within_edges hne true).1 ((h.outlet (hv hz)).resolve_right
      fun h => hne (seam_sub g h)))
  · intro z hz
    by_cases he : z ∈ S
    · exact .inr he
    have hne : z ∉ g.boundary := fun hh => he (hs hh)
    have hi := (h.middle (g.inner_joint_subset hz)).resolve_right fun h => hne (seam_sub g h)
    exact .inl ⟨hb' z he hi.1,fun h => hi.2 (interior_subset h)⟩
  intro z hz
  by_cases he : z ∈ S
  · exact .inr he
  have hne : z ∉ g.boundary := fun hh => he (hs hh)
  have hi := (h.remainder ⟨hb hz.1,fun h => hz.2 (into_hole hne h)⟩).resolve_right
    fun h => hne (seam_sub g h)
  exact .inl (hi.imp (fun h => h.imp (within_edges hne false).1 (within_edges hne true).1)
    (into_joint hne))

theorem Opens.inner (h : g.Opens P B U V) : g.inner.Opens P B U V :=
  h.inner_on Subset.rfl Subset.rfl Subset.rfl Subset.rfl (interior_subset.trans h.hole)
    (fun _ _ h => h) (fun _ _ h => h)

theorem Opens.opened (h : g.Opens P B U V) :
    (g.opened B U V).Opens P (interior B) (interior U) (interior V) :=
  h.inner_on subset_union_left interior_subset interior_subset interior_subset (interior_mono h.hole)
    (fun _ hz hx => into hx fun hf => hz (.inr (.inl (.inl hf))))
    (fun _ hz hx => into hx fun hf => hz (.inr (.inl (.inr hf))))

end UniqueCFT.Entropy.Sweep.Curve.Gate
end
