module

public import UniqueCFT.Entropy.Pulse.Variation.Panel
public import UniqueCFT.Entropy.Pulse.Variation.Four
public import UniqueCFT.Conformal.Pressure.Variation.Alignment
public import UniqueCFT.Conformal.Pressure.AlignedMatched

/-! The two finite stacks are taken in the same marked interval.
One bound covers the costs of their two endpoints in both placements.
The resulting four-step comparison needs no uniform Lipschitz bound on
the approximating shapes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp
open PulseWord PulseWord.Algebra Pressure UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {R h τ k : ℝ}
    {U : Frames G.net G.vacuum h τ k} {V : RailMotion G.net G.vacuum R}
    {c : DiskSeam U R} {s : Speed R h τ k} {l p q r l' r' : Path}
    {d : Rejoins c V s} {D : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}
    {K : Kinematics G} {u t b M γ : ℝ} {m j : Index s p q} {i : Bool}

omit [TopologicalSpace.SeparableSpace H] in
private theorem enlarge {ι : Type} [Preorder ι] {r : RailFamily G.vacuum ι}
    {a : Placement r} {i j : ι} {C C' : ℝ} {p w : ℝ → ℝ}
    (h : C ≤ C') (ha : Nonempty (AlignedPair G a i j u t γ C p w)) :
    Nonempty (AlignedPair G a i j u t γ C' p w) := by
  obtain ⟨e⟩ := ha
  exact ⟨{e with density := e.density.enlarge h}⟩

theorem Panel.aligns (P : Panel m j i u t b M γ) (d : Rejoins c V s)
    (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (C : CutData K.system) (hd : SidePrices K v c V s)
    (hw : Path.Straight (l++p++r)) :
    ∃ B, 0 ≤ B ∧ ∀ f, f = target m i ∨ f = target j i → ∀ w,
      (Band u t b γ f w ∧ w ≤ f) →
      Nonempty (AlignedPair G (placement d P.endpoint hw D v) (read j i f) (read j i w) u t γ B f w) := by
  obtain ⟨B,hB,h₁⟩ := align d P.endpoint hw D v K C hd m i P.inside
  obtain ⟨B',_,h₂⟩ := align d P.endpoint hw D v K C hd j i P.inside
  refine ⟨max B B',hB.trans (le_max_left _ _),fun f he w hw => ?_⟩
  have hl := P.level_le he hw
  have hf := (P.level_inside he hw).fixed.trans (P.endpoint_fixed he).symm
  have hs := P.difference he hw
  rcases he with rfl|rfl
  · rw [P.read_low] at hl hf hs ⊢
    exact enlarge (le_max_left _ _) (h₁ _ hl hf _ _ hs)
  · rw [Panel.read_high] at hl hf hs ⊢
    exact enlarge (le_max_right _ _) (h₂ _ hl hf _ _ hs)

theorem Panel.alterations (P : Panel m j i u t b M γ)
    (C : CutData K.system) (hd : SidePrices K v c V s) (ho : Openings d D v)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r')) :
    LocalAlterations (placement d P.endpoint hw D v) (placement d P.endpoint hw' D v)
      (m,m) (j,j) := by
  obtain ⟨B,hB,h₁⟩ := P.aligns d D v C hd hw
  obtain ⟨B',_,h₂⟩ := P.aligns d D v C hd hw'
  obtain ⟨δ,hδ,step⟩ := ho P.endpoint hw hw' j i _ _ b P.width P.inside
  have he := aligned_alterations_below_matched
    (a := placement d P.endpoint hw D v) (b := placement d P.endpoint hw' D v)
    (read := fun w => (read j i w,read j i w))
    v P.low P.high P.agree P.margin hδ (hB.trans (le_max_left B B'))
    (fun β hβ hδ' _ hf _ _ hw hz hs =>
      step β hβ hδ' _ _ (P.level_inside hf hw) (P.level_inside hf hz) (P.single hf hw hz hs))
    (fun f hf w hw => ⟨enlarge (le_max_left _ _) (h₁ f hf w hw),
      enlarge (le_max_right _ _) (h₂ f hf w hw)⟩)
  rwa [P.read_low,Panel.read_high] at he

private theorem eq_of_zero (he : Path.endpoint p = Path.endpoint q)
    (hz : ¬ 0 < offset R h τ k p i) (j : Index s p q) :
    j.val i = curve s p i := by
  have hh : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ offset R h τ k p i - ε ≤ x →
      j.val i x = curve s p i x :=
    j.property.elim (fun hj => hj.near i) (fun hj => near_of_endpoint hj he i)
  obtain ⟨ε,hε,hh⟩ := hh
  funext x
  exact hh x ((le_total x ε).imp_right (fun hx => by linarith only [hz,hε,hx]))

theorem changes (C : CutData K.system) (hd : SidePrices K v c V s) (ho : Openings d D v) :
    Changes d D v := by
  intro l p q r l' r' he hw hw' i m j hm hf
  by_cases hL : 0 < offset R h τ k p i
  · obtain ⟨u,t,b,M,γ,P⟩ := exists_panel he hL hm hf
    exact P.alterations C hd ho hw hw'
  have hj : m = j := by
    apply Subtype.ext
    funext t
    by_cases ht : t = i
    · subst t
      exact (eq_of_zero he hL m).trans (eq_of_zero he hL j).symm
    have hti : t = !i := by cases t <;> cases i <;> simp_all only [Bool.not_true,
      Bool.not_false,not_true_eq_false]
    rwa [hti]
  subst j
  exact LocalAlterations.of_chain (.refl _)

theorem stages_of_openings (C : CutData K.system) (hd : SidePrices K v c V s)
    (ho : Openings d D v) (hs : Segments d D v) : Stages c V s D v :=
  Changes.stages (d := d) (changes (d := d) C hd ho) hs

end UniqueCFT.Entropy.Pulse.Variation
end
