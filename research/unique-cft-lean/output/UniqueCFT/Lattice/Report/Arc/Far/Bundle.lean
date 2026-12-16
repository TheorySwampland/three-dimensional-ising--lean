module

public import UniqueCFT.Lattice.Report.Arc.Far.Bounds
public import UniqueCFT.Lattice.Report.Arc.Divergence
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A finite array of translated readings may be replaced by a
reading supported outside a prescribed moving box. Each factor
is truncated in its own frame, before translating it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι τ : Type*} {B Y : Type} [CommRing B] [Algebra ℝ B]
    {s : Scale ι} {k : ι → ℕ} {u v : ι → Site} {J K : ι → Local B Y}

def bundle [Fintype τ] (F : τ → Local B Y) : Local B Y :=
  (Finset.univ : Finset τ).toList.foldr (fun i z => prod B Y (F i) z) (unit B Y)

theorem eval_bundle [Fintype τ] (x : Site → Y) (F : τ → Local B Y) :
    eval x (bundle F) = ∏ i, eval x (F i) := by
  rw [bundle,← Finset.prod_map_toList]
  induction (Finset.univ : Finset τ).toList with
  | nil => simp
  | cons i t ih => simp only [List.foldr_cons,eval_prod,List.map_cons,List.prod_cons,ih]

def Framed (s : Scale ι) (u : ι → Site) (k : ι → ℕ) (J : ι → Local B Y) : Prop :=
  ∃ G : ι → Local B Y, s.coarse.Rows G ∧ s.Rows (fun i => J i - G i) ∧
    ∀ i, Separation.Outside (u i) (k i) (G i)

theorem Framed.slow (h : Framed s u k J) : s.coarse.Rows J := by
  obtain ⟨G,hG,hE,_⟩ := h
  exact (hE.slow.add hG).congr fun i => sub_add_cancel _ _

theorem Framed.congr (h : Framed s u k J) (he : ∀ i, J i = K i) : Framed s u k K :=
  (funext he : J = K) ▸ h

theorem Framed.zero : Framed s u k (fun _ => (0 : Local B Y)) := by
  refine ⟨fun _ => 0,s.const_rows _,?_,fun _ _ _ _ => by simp⟩
  simpa only [sub_zero] using (Scale.Rows.zero (A := B) (Y := Y) s)

theorem Framed.one : Framed s u k (fun _ => unit B Y) := by
  refine ⟨fun _ => unit B Y,s.const_rows _,?_,fun _ _ _ _ => by simp⟩
  simpa only [sub_self] using (Scale.Rows.zero (A := B) (Y := Y) s)

theorem Framed.add (h : Framed s u k J) (h' : Framed s u k K) :
    Framed s u k (fun i => J i + K i) := by
  obtain ⟨G,hG,hE,ho⟩ := h
  obtain ⟨H,hH,hF,hp⟩ := h'
  refine ⟨_,hG.add hH,(hE.add hF).congr (fun _ => (add_sub_add_comm _ _ _ _).symm),?_⟩
  intro i x y he
  rw [map_add,map_add,ho i x y he,hp i x y he]

theorem Framed.sum (t : Finset τ) {F : τ → ι → Local B Y} (h : ∀ j, Framed s u k (F j)) :
    Framed s u k (fun i => ∑ j ∈ t, F j i) := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Framed.zero (s := s) (u := u) (k := k)
      (B := B) (Y := Y))
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

private theorem multiple (h : s.Rows J) {c : ι → ℝ} (hc : s.coarse.Bound c) :
    s.Rows (fun i => c i • J i) := by
  intro l p
  simp only [map_smul,map_smul_eq_mul,Real.norm_eq_abs]
  exact (h l p).left hc.abs

theorem Framed.smul (h : Framed s u k J) {c : ι → ℝ} (hc : s.coarse.Bound c) :
    Framed s u k (fun i => c i • J i) := by
  obtain ⟨G,hG,hE,ho⟩ := h
  refine ⟨_,multiple hG hc,(multiple hE hc).congr (fun _ => smul_sub _ _ _),?_⟩
  intro i x y he
  rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,ho i x y he]

variable [FiniteDimensional ℝ B]

theorem Framed.prod (h : Framed s u k J) (h' : Framed s u k K) :
    Framed s u k (fun i => Arc.prod B Y (J i) (K i)) := by
  have hk := h'.slow
  obtain ⟨G,hG,hE,ho⟩ := h
  obtain ⟨H,hH,hF,hp⟩ := h'
  refine ⟨_,hG.prod hH,((hE.prod hk).add (hF.left hG)).congr ?_,?_⟩
  · intro i
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_add_sub_cancel]
  intro i x y he
  rw [eval_prod,eval_prod,ho i x y he,hp i x y he]

theorem Framed.bundle [Fintype τ] {F : τ → ι → Local B Y}
    (h : ∀ j, Framed s u k (F j)) :
    Framed s u k (fun i => Far.bundle (fun j => F j i)) := by
  unfold Far.bundle
  induction (Finset.univ : Finset τ).toList with
  | nil => exact Framed.one
  | cons j _ ih => exact (h j).prod ih

omit [FiniteDimensional ℝ B] in
theorem Framed.translate (a : Y) (hk : near s k)
    (hv : Short s (fun i => latticeRadius (v i)))
    (hd : ∀ i, k i + k i < latticeRadius (v i-u i)) (F : Local B Y) :
    Framed s u k (fun i => shiftA B Y (v i) F) := by
  refine ⟨_,(truncated_rows s a k F).translate hv,
    ((trim_error a hk F).translate hv).congr (fun _ => map_sub _ _ _),?_⟩
  exact fun i => (truncate_reads a (k i) F).outside _ _ (hd i)

end UniqueCFT.Report.Arc.Far
end

