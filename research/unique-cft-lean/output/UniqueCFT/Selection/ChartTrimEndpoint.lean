module

public import UniqueCFT.Selection.ChartTrim
import Mathlib.Tactic.Linarith

/-! Endpoint rigidity by discarding a fixed number of layers near
each endpoint. Only an upper and a lower bound on the energy along
the confined paths are required in addition to the step estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X A Z : Type*} [MetricSpace X] [MetricSpace Z] {Y : ℝ → X} {G U : Set X}
    {g : ChartGrid A} {E : A → ℕ → ℝ} {z z' : A → ℕ → Z} {d : PowerControl}
    {x y : X} {i : ℕ → A} {l k : ℕ → ℕ} {f : X → Z} {ε δ : ℝ}

omit [MetricSpace X] in
theorem ReadsAtScale.close (hr : ReadsAtScale g Y U z f ε)
    (h : ∀ i k, dist (z i k) (z' i k) ≤ δ) :
    ReadsAtScale g Y U z' f (ε + δ) := by
  obtain ⟨B,T,m,hu⟩ := hr
  refine ⟨B,T,m,?_⟩
  intro i k ht hm hc
  obtain ⟨t,ha,hb⟩ := hu _ _ ht hm hc
  exact ⟨t,ha,(dist_triangle _ (z i k) _).trans (add_le_add hb (h i k))⟩

theorem HasPowerBudget.trim_close (h : HasPowerBudget g Y U d E z)
    (hb : BoundedEnergy g Y U E) (hl : AtEndpoint g Y U x i l)
    (hk : AtEndpoint g Y U y i k) (hlk : ∀ j, l j ≤ k j) (he : 0 < ε) :
    ∃ a : ℕ, ∀ᶠ j in atTop, dist (z (i j) (l j-a)) (z (i j) (k j-a)) ≤ ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨a,ha⟩ := h.small_trim hb hp
  obtain ⟨loss,T,m,ht,hseg⟩ := h
  refine ⟨a,?_⟩
  filter_upwards [ha a le_rfl hl, ha a le_rfl hk, hk.stays,hk.late.eventually_ge_atTop T,
    hl.long.eventually_ge_atTop (m+a), (ht.comp hk.late).eventually_le_const hp]
    with j he₁ he₂ hc hT hm hε
  have hle := Nat.sub_le_sub_right (hlk j) a
  obtain ⟨v,r,hs,hr⟩ := hseg _ _ _ hT (by omega : m ≤ l j-a) hle
    (g.confined_prefix hc (Nat.sub_le _ _))
  refine ((dist_le_Ico_sum_dist (z (i j)) hle).trans (d.path_length hle hs)).trans ?_
  have hh : ∑ n ∈ Finset.Ico (l j-a) (k j-a), |r n| ≤ ε/3 := hr.trans hε
  linarith only [(abs_lt.mp he₁).1,(abs_lt.mp he₂).2,hh]

theorem ReadsAtScale.excludes_bounded (hr : ReadsAtScale g Y U z f ε)
    (h : HasPowerBudget g Y U d E z) (hb : BoundedEnergy g Y U E)
    (hs : StableOn Y G) (hx : x ∈ G) (hy : y ∈ G)
    (hf : ContinuousAt f x) (hf' : ContinuousAt f y)
    (hsep : ε + ε < dist (f x) (f y))
    (hl : AtEndpoint g Y U x i l) (hk : AtEndpoint g Y U y i k)
    (hlk : ∀ j, l j ≤ k j) : False := by
  let δ := (dist (f x) (f y) - (ε + ε)) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hsep)
  obtain ⟨a,ha⟩ := h.trim_close hb hl hk hlk hd
  obtain ⟨u,hu,hu'⟩ := hr.endpoint hs hx hf (hl.trim hs hx a)
  obtain ⟨v,hv,hv'⟩ := hr.endpoint hs hy hf' (hk.trim hs hy a)
  have hle : dist (f x) (f y) ≤ ε + δ + ε := by
    apply le_of_tendsto (hu.dist hv)
    filter_upwards [hu',ha,hv'] with j hj hj' hj''
    rw [dist_comm] at hj''
    exact (dist_triangle4 (u j) (z (i j) (l j-a)) (z (i j) (k j-a)) (v j)).trans
      (add_le_add (add_le_add hj hj') hj'')
  unfold δ at hle
  linarith only [hsep,hle]

theorem endpoint_rigid_of_bounded_readouts {A Z : Type*} [MetricSpace Z]
    (hs : StableOn Y G)
    (hsep : ∀ x ∈ G ∩ closure U, ∀ y ∈ G ∩ closure U, x ≠ y →
      ∃ (g : ChartGrid A) (z : A → ℕ → Z) (f : X → Z) (ε : ℝ)
        (d : PowerControl) (E : A → ℕ → ℝ),
        ContinuousAt f x ∧ ContinuousAt f y ∧ ε + ε < dist (f x) (f y) ∧
        ReadsAtScale g Y U z f ε ∧ HasPowerBudget g Y U d E z ∧ BoundedEnergy g Y U E) :
    EndpointRigid Y G U := by
  intro a b x y hx hy ha hab hx' hy'
  by_contra hne
  have hlong := hs.long_of_ne hx ha (hab.mono fun _ h => h.1) hx' hy' hne
  have hxU : x ∈ closure U := isClosed_closure.mem_of_tendsto hx' (hab.mono fun _ hj =>
    subset_closure (hj.2 _ (left_mem_Icc.mpr hj.1)))
  have hyU : y ∈ closure U := isClosed_closure.mem_of_tendsto hy' (hab.mono fun _ hj =>
    subset_closure (hj.2 _ (right_mem_Icc.mpr hj.1)))
  obtain ⟨g,F,A,ε,d,E,hA,hA',he,hr,hb,hE⟩ := hsep x ⟨hx,hxU⟩ y ⟨hy,hyU⟩ hne
  obtain ⟨_,_,hle,hl,hk⟩ := g.select_endpoints hs hx hy ha hlong
    (hab.mono fun _ h => h.2) hx' hy'
  exact hr.excludes_bounded hb hE hs hx hy hA hA' he hl hk hle

end UniqueCFT.Selection
end
