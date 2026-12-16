module

public import UniqueCFT.Analysis.Rigidity.Ward.Ascent
public import UniqueCFT.Analysis.Rigidity.Ward.GridIdentification
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut

/-! Lattice-to-continuum Ward step. Only a real-coordinate identity
on the mesh is required. The finite-part limit and its differentiated
version are obtained by the shell estimates within this step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Grid radialCut separation site)
open Filter
open scoped Topology

variable {ι E F V W : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p Q : E →L[ℝ] F} {π δ : V →L[ℝ] W}
    {L : Kernel ι E V} {G : Kernel ι F W} {K : Kernel (Option ι) F W}
    {w : F} {b : ℕ}

theorem Flux.row_ascent (h : Flux D J S) (hb : 2 ≤ b)
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (hsep : ∀ u v, π u = π v → δ u = δ v → u = v)
    (hπ : ∀ x ∈ (separation ι).region, ∀ v, π (L x v) = G x (p ∘ v))
    (hs : ∀ x ∈ (separation ι).region, Joint L x)
    (hG : WardLaw D G) (hg : ∀ y ∈ (separation ι).region, Joint G y)
    (hk : WardLaw D K) (hl : ∀ y ∈ (separation (Option ι)).region, Joint K y)
    (hK : RegularKernel K) (ht : TailKernel K) (hw : D w = 0)
    (ha : ∀ v (m : ℕ) (z : Grid (ι × Fin 3)), site b m z ∈ (separation ι).region →
      ∀ l : W →ₗ[ℝ] ℝ, Split radialCut (b:ℝ)⁻¹ p Q J G K w (site b m z) v l
        (l (δ (L (site b m z) v))))
    (hc : ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T radialCut (b:ℝ)⁻¹ D S J G K w v i) :
    WardLaw A L := by
  have hr : (b:ℝ)⁻¹ ∈ Set.Ioo 0 1 :=
    ⟨inv_pos.mpr (Profile.base_pos hb),inv_lt_one_of_one_lt₀ (Profile.base_one hb)⟩
  refine h.ascent hp hq hsep hπ ?_ hG hg hk (fun y hy => (hl y hy).toSlots)
    hK ht Profile.radialCut_cutoff hr hw hb ?_ hc
  · intro y hy v
    exact ((hs y hy).diff v).comp (f := fun z : Config ι => (z,v)) y
      (differentiableAt_id.prodMk (differentiableAt_const _))
  exact fun v => grid_identification (fun y hy => (hg y hy).toSlots) hr.1 (ha v)

end UniqueCFT.Rigidity.Ward
end
