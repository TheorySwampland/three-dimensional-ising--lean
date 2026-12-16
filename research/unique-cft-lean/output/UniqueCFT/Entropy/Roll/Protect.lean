module

public import UniqueCFT.Entropy.Roll.Annulus

/-! The two-guard estimate after displacement and orientation averaging.
All quantities are finite-lattice observations. The target probe varies
with the root and can be enlarged independently at each site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry Set Metric MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r : ℝ} {X G F K U V T : Set ℂ} {W : ℂ → Set ℂ}

structure Cover (s r : ℝ) (X G F K U V T : Set ℂ) : Prop where
  inner : 0 < s
  x : Window X
  g : Window G
  f : Window F
  k : Window K
  u : Window U
  v : Window V
  target : Window T
  subX : X ⊆ ball 0 r \ ball 0 s
  subG : G ⊆ ball 0 r \ ball 0 s
  subF : F ⊆ ball 0 r \ ball 0 s
  subK : K ⊆ ball 0 r \ ball 0 s
  subU : U ⊆ ball 0 r \ ball 0 s
  subT : T ⊆ U
  guards : Disjoint X G
  wings : Disjoint U V
  farX : Disjoint F X
  farG : Disjoint K G
  both : T ⊆ F ∩ K
  full : ball (0:ℂ) r \ ball 0 s ⊆ X ∪ G ∪ U ∪ V
  paid : ball (0:ℂ) r \ ball 0 s ⊆ F ∪ K

namespace Cover

variable (c : Cover s r X G F K U V T) (h : StripEntropy S M)
    (hw : Probe W) (he : ∀ z ∈ T, W z ⊆ X ∪ G ∪ V)
include c h hw he

omit hw in
theorem samples :
    ∀ᵐ ω ∂law, sample S W T ω ≤
      sample S (fun _ => X) F ω + sample S (fun _ => G) K ω +
        cmi S (sites ω V) (sites ω (ball 0 s ∪ (X ∪ G))) (sites ω U) := by
  filter_upwards [ae_clock c.inner r] with ω ho
  have hc := (window_annulus s r).bounded
  have hp := sites_mono (c.f.union c.k).bounded c.paid ω
  have ht := sites_mono (c.f.inter c.k).bounded c.both ω
  have hx := c.x.union c.g
  have ha := sites_mono ((hx.union c.u).union c.v).bounded c.full ω
  rw [sites_union c.f.bounded c.k.bounded] at hp
  rw [sites_inter c.f.bounded c.k.bounded] at ht
  rw [sites_union (hx.union c.u).bounded c.v.bounded,
    sites_union hx.bounded c.u.bounded, sites_union c.x.bounded c.g.bounded] at ha
  rw [sites_union isBounded_ball hx.bounded, sites_union c.x.bounded c.g.bounded]
  have hd := Set.disjoint_left.mpr
    (show ∀ ⦃z : ℂ⦄, z ∈ T → z ∈ ball 0 s → False from
      fun _ hz => (c.subU (c.subT hz)).2)
  refine remote h.submod (sites_mono hc c.subX ω) (sites_mono hc c.subG ω)
    (sites_disjoint c.x c.g c.guards ω) (sites_mono hc c.subF ω) (sites_mono hc c.subK ω) hp
    (sites_disjoint c.f c.x c.farX ω) (sites_disjoint c.k c.g c.farG ω) ht ho
    (fun _ hi => history hi) (sites_mono hc c.subU ω) ha
    (sites_mono c.u.bounded c.subT ω) (sites_disjoint c.u c.v c.wings ω)
    (sites_disjoint c.target (window_ball _ _) hd ω)
    (fun i => sites ω (W (position ω i))) ?_
  intro i hi
  have hb := sites_mono (hx.union c.v).bounded
    (he _ ((mem_sites c.target.bounded).mp hi)) ω
  rwa [sites_union hx.bounded c.v.bounded, sites_union c.x.bounded c.g.bounded] at hb

theorem average :
    (∫ z in T, loss S (W z) z) ≤
      (∫ z in F, loss S X z) + (∫ z in K, loss S G z) +
        conditional (planeReading S) (ball 0 s ∪ (X ∪ G)) U V := by
  obtain ⟨ha, ea⟩ := hw.average h.translate h.site c.target
  obtain ⟨hf, ef⟩ := (constant c.x).average h.translate h.site c.f
  obtain ⟨hk, ek⟩ := (constant c.g).average h.translate h.site c.k
  obtain ⟨hc, ec⟩ := conditional_mean S c.u ((window_ball 0 s).union (c.x.union c.g)) c.v
  rw [← ea, ← ef, ← ek, ← ec, ← integral_add hf hk]
  have hj : Integrable (fun ω =>
      sample S (fun _ => X) F ω + sample S (fun _ => G) K ω) law := hf.add hk
  rw [← integral_add hj hc]
  exact integral_mono_ae ha (hj.add hc) (c.samples h he)

end Cover
end UniqueCFT.Entropy.Sweep.Roll.Guard
end
