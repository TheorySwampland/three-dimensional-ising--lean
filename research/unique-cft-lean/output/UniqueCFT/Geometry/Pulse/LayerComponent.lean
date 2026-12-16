module

public import UniqueCFT.Geometry.Pulse.LayerPath
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! Cutting off one component of a flat plateau. A masked profile
retains its Lipschitz bound across the cut since the two profiles agree
at every point off the open set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set
open scoped Classical

variable {L : ℝ} {f g : ℝ → ℝ} {A : Set ℝ} {i : ℝ}

def mask (A : Set ℝ) (i : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ connectedComponentIn A i then f x else g x

theorem mask_le (A : Set ℝ) (i : ℝ) (hm : f ≤ g) :
    f ≤ mask A i f g ∧ mask A i f g ≤ g := by
  constructor <;> intro x <;> unfold mask <;> split <;> first | exact le_rfl | exact hm x

private theorem between {x y : ℝ} (hx : x ∈ connectedComponentIn A i)
    (hy : y ∉ connectedComponentIn A i) : ∃ z ∈ uIcc x y, z ∉ A := by
  refine not_subset.mp fun h => hy ?_
  rw [connectedComponentIn_eq hx]
  exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc h right_mem_uIcc

theorem Lip.mask (hf : Lip f) (hg : Lip g) (ha : {x | g x ≠ f x} ⊆ A) (i : ℝ) :
    Lip (Layer.mask A i f g) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  have he (x y) (hx : x ∈ connectedComponentIn A i) (hy : y ∉ connectedComponentIn A i) :
      |f x - g y| ≤ (|C| + |D|) * |x-y| := by
    obtain ⟨z,hz,ho⟩ := between hx hy
    have he : g z = f z := by_contra fun h => ho (ha h)
    have h₁ : |x-z| ≤ |x-y| := by
      rw [abs_sub_comm x z,abs_sub_comm x y]
      exact abs_sub_left_of_mem_uIcc hz
    have h₂ : |z-y| ≤ |x-y| := by
      rw [abs_sub_comm z y,abs_sub_comm x y]
      exact abs_sub_right_of_mem_uIcc hz
    rw [add_mul]
    refine (abs_sub_le (f x) (f z) (g y)).trans (add_le_add ?_ ?_)
    · exact (hC x z).trans (mul_le_mul (le_abs_self _) h₁ (abs_nonneg _) (abs_nonneg _))
    · rw [← he]
      exact (hD z y).trans (mul_le_mul (le_abs_self _) h₂ (abs_nonneg _) (abs_nonneg _))
  refine ⟨|C| + |D|,fun x y => ?_⟩
  unfold Layer.mask
  split <;> split
  · exact (hC x y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (abs_nonneg _))
  · exact he x y (by assumption) (by assumption)
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact he y x (by assumption) (by assumption)
  · exact (hD x y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _))

theorem Profile.mask (hf : Profile L f) (hg : Profile L g)
    (ha : {x | g x ≠ f x} ⊆ A) (i : ℝ) : Profile L (Layer.mask A i f g) := by
  obtain ⟨r,hr,h₁⟩ := hf.near
  obtain ⟨s,hs,h₂⟩ := hg.near
  refine ⟨hf.lip.mask hg.lip ha i,min r s,lt_min hr hs,fun x hx => ?_⟩
  unfold Layer.mask
  split
  · exact h₁ x (hx.imp (fun h => h.trans (min_le_left _ _))
      (fun h => (sub_le_sub_left (min_le_left _ _) _).trans h))
  · exact h₂ x (hx.imp (fun h => h.trans (min_le_right _ _))
      (fun h => (sub_le_sub_left (min_le_right _ _) _).trans h))

theorem mask_inside (ho : IsOpen A) (ha : closure {x | g x ≠ f x} ⊆ A) (i : ℝ) :
    closure {x | g x ≠ mask A i f g x} ⊆ connectedComponentIn A i := by
  have hd : {x | g x ≠ mask A i f g x} ⊆ {x | g x ≠ f x} ∩ connectedComponentIn A i := by
    intro x hx
    have hm : x ∈ connectedComponentIn A i := by
      by_contra h
      exact hx (by simp [mask,h])
    exact ⟨fun he => hx (by simp [mask,hm,he]),hm⟩
  intro x hx
  have hu := ha (closure_mono (hd.trans inter_subset_left) hx)
  obtain ⟨y,hy,hg⟩ := mem_closure_iff.mp hx _ ho.connectedComponentIn (mem_connectedComponentIn hu)
  rw [connectedComponentIn_eq (hd hg).2, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hu

theorem mask_outside (ho : IsOpen A) (i : ℝ) (f g : ℝ → ℝ) :
    closure {x | mask A i f g x ≠ f x} ⊆
      closure {x | g x ≠ f x} ∩ (connectedComponentIn A i)ᶜ := by
  refine closure_minimal ?_ (isClosed_closure.inter ho.connectedComponentIn.isClosed_compl)
  intro x hx
  have hn : x ∉ connectedComponentIn A i := fun h => hx (by simp [mask,h])
  exact ⟨subset_closure (show x ∈ {y | g y ≠ f y} from fun h => hx (by simp [mask,hn,h])),hn⟩

theorem compact_inside_interval {K : Set ℝ} (hk : IsCompact K) (hn : K.Nonempty)
    (ho : IsOpen A) (hs : K ⊆ connectedComponentIn A i) :
    ∃ b d, K ⊆ Ioo b d ∧ Icc b d ⊆ connectedComponentIn A i := by
  obtain ⟨x,hx⟩ := hk.exists_isLeast hn
  obtain ⟨y,hy⟩ := hk.exists_isGreatest hn
  obtain ⟨b,u,hb,hb'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.connectedComponentIn.mem_nhds (hs hx.1))
  obtain ⟨v,d,hd,hd'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.connectedComponentIn.mem_nhds (hs hy.1))
  obtain ⟨b',hb₁,hb₂⟩ := exists_between hb.1
  obtain ⟨d',hd₁,hd₂⟩ := exists_between hd.2
  exact ⟨b',d',fun _ hz => ⟨hb₂.trans_le (hx.2 hz),(hy.2 hz).trans_lt hd₁⟩,
    isPreconnected_connectedComponentIn.Icc_subset
      (hb' ⟨hb₁,hb₂.trans hb.2⟩) (hd' ⟨hd.1.trans hd₁,hd₂⟩)⟩

end UniqueCFT.Geometry.Pulse.Layer
end
