module

public import UniqueCFT.Analysis.Rigidity.Ward.Approximation

/-! One coefficient order of the Ward induction. A common radius
is used for the lattice response, while each fixed tuple of external
marks may have its own normalized finite-difference operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Cutoff separation)
open Filter
open scoped Topology

variable {ι E F V W : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p Q : E →L[ℝ] F} {π δ : V →L[ℝ] W}
    {L : Kernel ι E V} {G : Kernel ι F W} {K : Kernel (Option ι) F W}
    {χ : Position → ℝ} {R r : ℝ} {w : F}

theorem Flux.lift (h : Flux D J S)
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (hsep : ∀ u v, π u = π v → δ u = δ v → u = v)
    (hπ : ∀ x ∈ (separation ι).region, ∀ v, π (L x v) = G x (p ∘ v))
    (hs : ∀ x ∈ (separation ι).region, ∀ v, DifferentiableAt ℝ (fun z => L z v) x)
    (hG : WardLaw D G) (hg : ∀ y ∈ (separation ι).region, Joint G y)
    (hk : WardLaw D K) (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ R) (hr : r ∈ Set.Ioo 0 1) (hw : D w = 0)
    (ha : ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v, FinitePart T (fun y n => approximation χ r p Q J G K w n y v)
        (fun y => δ (L y v)))
    (hb : ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ Y v, Removable T r (fun y n => defect Y χ D S G K w (logRadius r n) y v)) :
    WardLaw A L := by
  intro x hx Y
  have h₀ := (separation ι).region_open.mem_nhds hx
  refine lift_coefficient hp hsep (eventually_of_mem h₀ hπ) (hs x hx) (hG x hx Y) ?_
  obtain ⟨T,hxT,hδ,hT⟩ := LocallyCompactSpace.local_compact_nhds x _ h₀
  refine FinitePart.orbit (G := approximation χ r p Q J G K w)
    (R := fun n y v => defect Y χ D S G K w (logRadius r n) y (p ∘ v))
    hT hxT (ha T hT hδ)
    (fun v => (hb T hT hδ Y (p ∘ v)).part ⟨hr.1.le,hr.2⟩) ?_ ?_
  · filter_upwards [separation_eventually hT hδ R hr] with n hn X t hXt hX
    have h₁ := hg (X t) (hδ hXt)
    exact h.approximation_deriv hp hq hk hl hK ht hχ hr.1 (hn _ hXt) hw hX h₁.toSlots
      (hG _ (hδ hXt) Y) (fun v => (h₁.diff v).comp (f := fun z : Config ι => (z,v)) (X t)
        (differentiableAt_id.prodMk (differentiableAt_const _)))
  exact fun v => δ.differentiableAt.comp x (hs x hx v)

end UniqueCFT.Rigidity.Ward
end
