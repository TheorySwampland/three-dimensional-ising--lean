module

public import UniqueCFT.Entropy.Pulse.ArmBorder
import Mathlib.Tactic.Linarith

/-! Exact exterior domains in the original frame. Equality of projected
margins alone would not identify the open arms in spacetime. The
spacelike tests below include the entire transported boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p r : Path} {b : Shape}
    {i : Rails (2*R) (duration h (l++p++r))}

def armProjection (R h τ k : ℝ) (side : Bool) (w : Path) (z : Point) : Prop :=
  |z.2.2| < R ∧ width R z.2.2 < orient side z.2.1 ∧
    orient side z.2.1 < width R z.2.2 + duration h w + endBend h τ k w * z.2.2

theorem outward_iff_border (s : Speed R h τ k) (side : Bool) (w : Path) (z : Point) :
    z ∈ outward R h τ k side w ↔
      armProjection R h τ k side w z ∧ ∀ y ∈ armBorder R h τ k side w, spacelike z y := by
  rw [outward,arm_eq_rawArm _ _ _ (continuous_pathBend _ _ _ _) (continuous_pathDrift _ _ _ _)]
  have he := (trajectory_end k w s.step s.shoulder s.short).1
  have hd := duration_nonneg s.step.le w
  constructor
  · rintro ⟨⟨hu,hx,hr⟩,ht,hb⟩
    rw [he] at ht
    refine ⟨⟨hu,hx,ht⟩,?_⟩
    rintro _ ((⟨u,h,rfl⟩|⟨u,h,rfl⟩)|hy)
    · exact hr u h
    · simpa only [one_mul,sweepPoint] using hb (u,1) (Or.inl ⟨h,rfl⟩)
    obtain ⟨j,t,hT,rfl⟩ := mem_iUnion.mp hy
    have hu' : orient j R ∈ ({-R,R} : Set ℝ) := by cases j <;> simp
    rcases hd.eq_or_lt with hd | hd
    · have hz : t = 0 := hT.2.trans_eq hd.symm |>.antisymm hT.1
      subst t
      simpa only [zero_mul,sweepPoint] using hb (orient j R,0)
        (Or.inr ⟨hu',le_rfl,zero_le_one⟩)
    simpa only [div_mul_cancel₀ _ hd.ne',sweepPoint] using
      hb (orient j R,t/duration h w) (Or.inr ⟨hu',div_nonneg hT.1 hd.le,(div_le_one hd).mpr hT.2⟩)
  · rintro ⟨⟨hu,hx,ht⟩,hb⟩
    refine ⟨⟨hu,hx,fun _ h => hb _ (Or.inl (Or.inl (mem_image_of_mem _ h)))⟩,
      by rwa [he],?_⟩
    intro y hy
    rcases hy with hY|hY
    · rw [show y.2 = 1 from hY.2,one_mul]
      exact hb _ (Or.inl (Or.inr (mem_image_of_mem _ hY.1)))
    have hh : y.2 * duration h w ∈ Icc 0 (duration h w) :=
      ⟨mul_nonneg hY.2.1 hd,mul_le_of_le_one_left hd hY.2.2⟩
    obtain ⟨j,hj⟩ : ∃ j : Bool, orient j R = y.1 := by
      rcases hY.1 with hu | hu
      · exact ⟨false,hu.symm⟩
      · exact ⟨true, (show y.1 = R from hu).symm⟩
    rw [← hj]
    exact hb _ (Or.inr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ hh⟩))

theorem body_eq_transport (s : Speed R h τ k) (A : RailPiece R) (side : Bool) (w v : Path)
    (he : A.border = transport h τ k v '' armBorder R h τ k side w)
    (hm : ∀ z, 0 < A.margin (transport h τ k v z).2 ↔ armProjection R h τ k side w z) :
    A.body = transport h τ k v '' outward R h τ k side w := by
  have hc (z : Point) : transport h τ k v z ∈ A.body ↔ z ∈ outward R h τ k side w := by
    simp only [RailPiece.body,mem_ofPred_eq,hm,he,forall_mem_image,transport_spacelike,
      outward_iff_border s]
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun z => (hc z).mpr)
  intro z hz
  obtain ⟨y,hy⟩ := (pathFrame h τ k true v).surjective z
  rw [pathFrame_right] at hy
  exact ⟨y,(hc y).mp (hy.symm ▸ hz),hy⟩

theorem Placed.left_body (ha : Placed s l p r b i) (hb : Outward s p b) :
    (leftArmPiece h τ k l i).body = transport h τ k l '' pathArm R h τ k false l := by
  apply body_eq_transport s _ false l.reverse l (ha.left_border_eq hb)
  intro z
  rw [show (transport h τ k l z).2 =
    (z.2.1 + duration h l + endBend h τ k l * z.2.2,z.2.2) from rfl,
    leftArmPiece_margin,armProjection,duration_reverse,endBend_reverse,orient_false]
  constructor <;> rintro ⟨hu,hx,hy⟩ <;> exact ⟨hu,by linarith only [hy],by linarith only [hx]⟩

theorem Placed.right_body (ha : Placed s l p r b i) (hb : Outward s p b)
    (hw : Path.Straight (l++p++r)) :
    (rightArmPiece h τ k (l++p) i).body =
      transport h τ k l '' (transport h τ k p '' pathArm R h τ k true r) := by
  rw [image_image,show (fun x => transport h τ k l (transport h τ k p x)) =
    transport h τ k (l++p) from (funext (transport_append h τ k l p)).symm]
  apply body_eq_transport s _ true r (l++p) (ha.right_border_eq hb hw)
  intro z
  have he : endBend h τ k (l++p) + endBend h τ k r = 0 := by
    rw [← endBend_append]
    obtain ⟨n,hn⟩ := hw
    rw [endBend,hn]
    simp [Path.coords,Path.horizontal]
  have hv := congrArg (· * z.2.2) he
  rw [show (transport h τ k (l++p) z).2 =
    (z.2.1 + duration h (l++p) + endBend h τ k (l++p)*z.2.2,z.2.2) from rfl,
    rightArmPiece_margin,armProjection,orient_true]
  have hd := duration_append h (l++p) r
  constructor <;> rintro ⟨hu,hx,hy⟩ <;>
    exact ⟨hu,by linarith only [hx],by linarith only [hy,hv,hd]⟩

end UniqueCFT.Entropy.Pulse.Variation
end
