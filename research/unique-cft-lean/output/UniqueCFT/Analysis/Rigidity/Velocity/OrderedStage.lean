module

public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedJoint

/-! A stage retains a finite configuration only if it can be
extended, without changing any of its velocities, by each possible
next batch of points. The admissible set is compact and convex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

universe u

structure Rule.{w} (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  configs : ∀ {ι : Type w}, (ι → E) → Set (ι → E)
  restrict : ∀ {ι τ : Type w} {p V : ι → E}, V ∈ configs p → ∀ e : τ → ι,
    V ∘ e ∈ configs (p ∘ e)
  convex : ∀ {ι : Type w} (p : ι → E), Convex ℝ (configs p)
  compact : ∀ {ι : Type w} (p : ι → E), IsCompact (configs p)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Rule.{u} E} {S : Set E} {n : ℕ} {ι κ τ : Type u}

def basePart (W : ι ⊕ κ → E) (i : ι) := W (.inl i)

def stage (κ : Type u) (S : Set E) (G : Rule.{u} E) :
    ℕ → {ι : Type u} → (ι → E) → Set (ι → E)
  | 0, _, p => G.configs p
  | n+1, _, p => G.configs p ∩
      ⋂ q : κ → S, basePart '' stage κ S G n (Sum.elim p (fun j => (q j).val))

variable {p V : ι → E}

theorem stage_start (h : V ∈ stage κ S G n p) : V ∈ G.configs p := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem stage_iff :
    V ∈ stage κ S G (n+1) p ↔ V ∈ G.configs p ∧
      ∀ q : κ → E, (∀ j, q j ∈ S) → ∃ W : κ → E,
        Sum.elim V W ∈ stage κ S G n (Sum.elim p q) := by
  constructor
  · intro h
    refine ⟨h.1,fun q hq => ?_⟩
    obtain ⟨U,hU,hV⟩ := mem_iInter.mp h.2 (fun j => ⟨q j,hq j⟩)
    refine ⟨fun j => U (.inr j),?_⟩
    have he : Sum.elim V (fun j => U (.inr j)) = U := by
      funext i
      cases i with
      | inl i => exact (congrFun hV i).symm
      | inr => rfl
    rw [he]
    exact hU
  rintro ⟨h,hq⟩
  refine ⟨h,mem_iInter.mpr fun q => ?_⟩
  obtain ⟨W,hW⟩ := hq (fun j => (q j).val) (fun j => (q j).property)
  exact ⟨_,hW,rfl⟩

theorem stage_restrict (h : V ∈ stage κ S G n p) (e : τ → ι) :
    V ∘ e ∈ stage κ S G n (p ∘ e) := by
  induction n generalizing ι τ with
  | zero => exact G.restrict h e
  | succ n ih =>
    refine stage_iff.mpr ⟨G.restrict (stage_start h) e,fun q hq => ?_⟩
    obtain ⟨W,hW⟩ := (stage_iff.mp h).2 q hq
    have he (f : ι → E) (g : κ → E) :
        Sum.elim f g ∘ Sum.map e id = Sum.elim (f ∘ e) g := by
      funext i
      cases i <;> rfl
    exact ⟨W,by simpa only [he] using ih hW (Sum.map e id)⟩

theorem stage_convex (p : ι → E) : Convex ℝ (stage κ S G n p) := by
  induction n generalizing ι with
  | zero => exact G.convex _
  | succ n ih =>
    intro V hV W hW a b ha hb hab
    refine stage_iff.mpr ⟨G.convex _ (stage_start hV) (stage_start hW)
      ha hb hab,fun q hq => ?_⟩
    obtain ⟨v,hv⟩ := (stage_iff.mp hV).2 q hq
    obtain ⟨w,hw⟩ := (stage_iff.mp hW).2 q hq
    refine ⟨a • v+b • w,?_⟩
    rw [show Sum.elim (a • V+b • W) (a • v+b • w) =
      a • Sum.elim V v + b • Sum.elim W w by funext i; cases i <;> rfl]
    exact ih _ hv hw ha hb hab

omit [InnerProductSpace ℝ E] in
theorem basePart_continuous : Continuous (basePart (E := E) (ι := ι) (κ := κ)) :=
  continuous_pi fun i => continuous_apply (Sum.inl i : ι ⊕ κ)

theorem stage_compact (p : ι → E) :
    IsCompact (stage κ S G n p) := by
  induction n generalizing ι with
  | zero => exact G.compact _
  | succ n ih =>
    rw [stage]
    exact (G.compact _).inter_right
      (isClosed_iInter fun q => ((ih _).image basePart_continuous).isClosed)

end UniqueCFT.Rigidity.Velocity
end
