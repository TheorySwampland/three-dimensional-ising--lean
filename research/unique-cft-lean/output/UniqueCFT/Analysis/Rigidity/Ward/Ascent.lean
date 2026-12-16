module

public import UniqueCFT.Analysis.Rigidity.Ward.ContactLimit
public import UniqueCFT.Analysis.Rigidity.Ward.GridPart
public import UniqueCFT.Analysis.Rigidity.Ward.Induction
public import UniqueCFT.Analysis.Rigidity.Ward.RegulatedContinuous

/-! Ascent by one order from actual collision estimates and the
single differentiated grid identity. All statements at the added
point involve only the lower order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Cutoff separation)
open Filter
open scoped Topology

variable {ι E F V W : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p Q : E →L[ℝ] F} {π δ : V →L[ℝ] W}
    {L : Kernel ι E V} {G : Kernel ι F W} {K : Kernel (Option ι) F W}
    {χ : Position → ℝ} {R r : ℝ} {w : F} {b : ℕ}

theorem approximation_continuous (hg : ∀ y ∈ (separation ι).region, Joint G y)
    (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ R) (hr : r ∈ Set.Ioo 0 1)
    (T : Set (Config ι)) (hT : IsCompact T) (hδ : T ⊆ (separation ι).region) (v : ι → E) :
    ∀ᶠ n : ℕ in atTop,
      ContinuousOn (fun y => approximation χ r p Q J G K w n y v) T := by
  have hc (u : ι → F) : ContinuousOn (fun y => G y u) T := by
    intro y hy
    exact (((hg y (hδ hy)).diff u).continuousAt.comp (f := fun z : Config ι => (z,u))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  filter_upwards [separation_eventually hT hδ R hr] with n hn
  simp only [approximation,response,corrected,exp_logRadius hr.1]
  refine ContinuousOn.add (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun i _ => hc _))
    (continuousOn_finsetSum _ fun i _ => hc _)
  exact fun y hy => (regulated_continuous hK ht hχ (pow_pos hr.1 n) (hn y hy) w _).continuousWithinAt

variable [CompleteSpace F]

theorem Flux.ascent (h : Flux D J S)
    (hp : ∀ y, p (A y) = D (p y)) (hq : ∀ y, Q (A y) = D (Q y) + S (p y))
    (hsep : ∀ u v, π u = π v → δ u = δ v → u = v)
    (hπ : ∀ x ∈ (separation ι).region, ∀ v, π (L x v) = G x (p ∘ v))
    (hs : ∀ x ∈ (separation ι).region, ∀ v, DifferentiableAt ℝ (fun z => L z v) x)
    (hG : WardLaw D G) (hg : ∀ y ∈ (separation ι).region, Joint G y)
    (hk : WardLaw D K) (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ R) (hr : r ∈ Set.Ioo 0 1) (hw : D w = 0) (hb : 2 ≤ b)
    (ha : ∀ v, GridValue b (separation ι).region
      (fun y n => approximation χ r p Q J G K w n y v) (fun y => δ (L y v)))
    (hc : ∀ T : Set (Config ι), IsCompact T → T ⊆ (separation ι).region →
      ∀ v i, Contact T χ r D S J G K w v i) :
    WardLaw A L := by
  refine h.lift hp hq hsep hπ hs hG hg hk hl hK ht hχ hr hw ?_
    (fun T hT hδ Y v => Contact.defect (hc T hT hδ v) hr.1 Y)
  intro T hT hδ v
  refine (ha v).part hb (separation ι).region_open ?_ ?_ ?_ hT hδ
  · exact fun y hy => (δ.continuous.continuousAt.comp
      (hs y hy v).continuousAt).continuousWithinAt
  · exact fun U hU hδ' => approximation_continuous hg hK ht hχ hr U hU hδ' v
  intro U hU hδ'
  obtain ⟨l,hl,f,hf⟩ := Contact.limit (hc U hU hδ' (p ∘ v)) Q hU hδ' hK ht hχ hr
  exact ⟨f,l,hl,hf⟩

end UniqueCFT.Rigidity.Ward
end
