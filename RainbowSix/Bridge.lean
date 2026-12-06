import RainbowSix.Graph
import RainbowSix.Model

namespace RainbowSix
namespace Graph

variable {n : Nat} (G : Graph (Vertex n))

private theorem flip_coord_injective (x : Vertex n) {i j : Fin n}
    (h : RainbowSix.flip i x = RainbowSix.flip j x) : i = j := by
  apply Classical.byContradiction
  intro neq
  have he := congrFun h i
  simp only [RainbowSix.flip, if_pos rfl, if_neg neq] at he
  cases hbit : x i <;> simp [hbit] at he

private def allDirs : (d : Nat) → List (Fin d)
  | 0 => []
  | d+1 => 0 :: (allDirs d).map Fin.succ

private theorem mem_allDirs (i : Fin d) : i ∈ allDirs d := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [allDirs]
    · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j,ih j,rfl⟩))

private theorem allDirs_nodup (d : Nat) : (allDirs d).Nodup := by
  induction d with
  | zero => simp [allDirs]
  | succ d ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := List.mem_map.mp h
      have hj' := congrArg Fin.val hj
      change j.val + 1 = 0 at hj'
      omega
    · change ((allDirs d).map Fin.succ).Pairwise (· ≠ ·)
      rw [List.pairwise_map]
      exact ih.imp (fun ne eq => ne (Fin.succ_inj.mp eq))

/-- Turn an honest cube subgraph into the direction-list model. -/
def cubeModel (hp : G.Proper) : Model n where
  active x := x ∈ G.vertices
  options x := (allDirs n).filter (fun i => G.adj x (RainbowSix.flip i x))
  options_nodup x := List.Pairwise.sublist (List.filter_sublist (allDirs n)) (allDirs_nodup n)
  active_step := fun _ h => (G.ends (List.mem_filter.mp h).2).2
  undirected x i := by
    simp only [List.mem_filter, mem_allDirs, true_and, flip_twice]
    rw [G.symm x (RainbowSix.flip i x)]
  color x i := G.color x (RainbowSix.flip i x)
  reverse_color x i := by simpa only [flip_twice] using G.color_symm (RainbowSix.flip i x) x
  proper := fun {x i j} hi hj hc =>
    flip_coord_injective x (hp (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2 hc)

theorem mem_cubeModel_options (hp : G.Proper) {x : Vertex n} {i : Fin n} :
    i ∈ (G.cubeModel hp).options x ↔ G.adj x (RainbowSix.flip i x) = true := by
  simp [cubeModel,mem_allDirs]

theorem cubeModel_degree_eq (hp : G.Proper)
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v) (x : Vertex n) :
    (G.cubeModel hp).degree x = G.deg x := by
  classical
  let dirs := (G.cubeModel hp).options x
  let ns := dirs.map (fun d => RainbowSix.flip d x)
  have hn : ns.Nodup := by
    change (dirs.map (fun d => RainbowSix.flip d x)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact ((G.cubeModel hp).options_nodup x).imp (fun hi e => hi (flip_coord_injective x e))
  have hm (y : Vertex n) : y ∈ ns ↔ y ∈ G.neighbors x := by
    constructor
    · intro hy
      obtain ⟨i,hi,hy⟩ := List.mem_map.mp hy
      exact G.mem_neighbors.mpr (hy ▸ (G.mem_cubeModel_options hp).mp hi)
    · intro hy
      have ha := G.mem_neighbors.mp hy
      obtain ⟨i,hi⟩ := flip_of_cubeAdjacent (cube ha)
      exact List.mem_map.mpr ⟨i,(G.mem_cubeModel_options hp).mpr (hi ▸ ha),hi.symm⟩
  have eqLen := Nat.le_antisymm
    (length_le_of_nodup_contained hn (fun {y} h => (hm y).mp h))
    (length_le_of_nodup_contained (G.nodup_neighbors x) (fun {y} h => (hm y).mpr h))
  simpa [ns,dirs,Model.degree,Graph.deg] using eqLen

private theorem walk_of_cubeModel_legal (hp : G.Proper) (x : Vertex n) (ds : List (Fin n)) :
    (G.cubeModel hp).legal x ds → G.walk (trace x ds) := by
  induction ds generalizing x with
  | nil => simp [trace,walk]
  | cons i ds ih =>
    intro h
    change i ∈ (G.cubeModel hp).options x ∧ (G.cubeModel hp).legal (RainbowSix.flip i x) ds at h
    have a := (G.mem_cubeModel_options hp).mp h.1
    have w := ih _ h.2
    cases ds with
    | nil => exact ⟨a,w⟩
    | cons j js => exact ⟨a,w⟩

private theorem colors_of_cubeModel_trace (hp : G.Proper) (x : Vertex n) (ds : List (Fin n)) :
    G.pathColors (trace x ds) = (G.cubeModel hp).colors x ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons i ds ih =>
    cases ds with
    | nil => rfl
    | cons j js =>
      change G.color x (RainbowSix.flip i x) :: G.pathColors (trace (RainbowSix.flip i x) (j::js)) =
        G.color x (RainbowSix.flip i x) :: (G.cubeModel hp).colors (RainbowSix.flip i x) (j::js)
      rw [ih]

theorem rainbowPath_of_cubeModel (hp : G.Proper) {x : Vertex n} {ds : List (Fin n)}
    (h : (G.cubeModel hp).RainbowPath x ds) : G.RainbowPath (trace x ds) := by
  refine ⟨h.2.2.1, G.walk_of_cubeModel_legal hp x ds h.2.1, ?_⟩
  rw [G.colors_of_cubeModel_trace hp x ds]
  exact h.2.2.2

private theorem trace_length_add_one (x : Vertex n) (ds : List (Fin n)) :
    (trace x ds).length = ds.length + 1 := by
  induction ds generalizing x with
  | nil => rfl
  | cons i ds ih => simp only [trace,List.length_cons,ih]

/-- Every nonempty properly colored cube subgraph with minimum degree six has
a six-edge rainbow simple path. -/
theorem hasSix_of_cube_minDegree
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v) (hp : G.Proper)
    (hne : G.vertices ≠ []) (hd : ∀ x ∈ G.vertices, 6 ≤ G.deg x) : G.HasSix := by
  have hd' : ∀ x, (G.cubeModel hp).active x → 6 ≤ (G.cubeModel hp).degree x := by
    intro x hx
    rw [G.cubeModel_degree_eq hp cube]
    exact hd x hx
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil G.vertices hne
  obtain ⟨a,b,c,d,e,f,h⟩ := (G.cubeModel hp).rooted_six hd' (x := x) hx
  exact ⟨trace x [a,b,c,d,e,f], by rw [trace_length_add_one]; rfl, G.rainbowPath_of_cubeModel hp h⟩

private def parityAlong : List (Fin n) → Vertex n → Bool
  | [], _ => false
  | i :: is, x => Bool.xor (x i) (parityAlong is x)

private theorem parityAlong_flip (i : Fin n) (x : Vertex n)
    (l : List (Fin n)) (hn : l.Nodup) :
    parityAlong l (RainbowSix.flip i x) =
      if i ∈ l then !(parityAlong l x) else parityAlong l x := by
  induction l with
  | nil => simp [parityAlong]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    simp only [parityAlong,ih hl]
    by_cases h : j = i
    · subst j
      simp only [RainbowSix.flip, if_pos rfl, List.mem_cons_self, if_false, hj]
      cases x i <;> cases parityAlong l x <;> decide
    · simp only [RainbowSix.flip, if_neg h, List.mem_cons, Ne.symm h, false_or]
      by_cases hm : i ∈ l <;> simp only [hm, if_true, if_false]
      cases x j <;> cases parityAlong l x <;> decide

def cubeParity (x : Vertex n) : Bool := parityAlong (allDirs n) x

theorem cube_bipartite
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v) : G.Bipartite cubeParity := by
  intro u v huv
  obtain ⟨i,rfl⟩ := flip_of_cubeAdjacent (cube huv)
  unfold cubeParity
  rw [parityAlong_flip i u _ (allDirs_nodup n), if_pos (mem_allDirs i)]
  cases parityAlong (allDirs n) u <;> decide

private theorem flip_other (x : Vertex n) {i j : Fin n} (h : i ≠ j) :
    RainbowSix.flip j x i = x i := by simp [RainbowSix.flip,h]

private theorem flip_at (x : Vertex n) (i : Fin n) :
    RainbowSix.flip i x i = !(x i) := by simp [RainbowSix.flip]

private theorem two_step_neighbor {v y : Vertex n} (hny : v ≠ y)
    {i j k l : Fin n}
    (hy₁ : y = RainbowSix.flip j (RainbowSix.flip i v))
    (hy₂ : y = RainbowSix.flip l (RainbowSix.flip k v)) : k = i ∨ k = j := by
  by_cases hk : k = i
  · exact Or.inl hk
  by_cases hk' : k = j
  · exact Or.inr hk'
  have unchanged : y k = v k := by
    conv => lhs; rw [hy₁]
    rw [flip_other _ hk', flip_other _ hk]
  by_cases hl : l = k
  · subst l
    exact (hny (by rw [hy₂, flip_twice])).elim
  have changed : y k = !(v k) := by
    conv => lhs; rw [hy₂]
    rw [flip_other _ (Ne.symm hl), flip_at]
  have no := unchanged.symm.trans changed
  cases hbit : v k <;> simp [hbit] at no

theorem cube_k23Free
    (cube : ∀ {u v}, G.adj u v = true → CubeAdjacent u v) : G.K23Free := by
  intro v y x z w hvy hxz hxw hzw hvx hvz hvw hyx hyz hyw
  obtain ⟨i,rfl⟩ := flip_of_cubeAdjacent (cube hvx)
  obtain ⟨j,h₁⟩ := flip_of_cubeAdjacent (cube (G.flip hyx))
  obtain ⟨k,hk⟩ := flip_of_cubeAdjacent (cube hvz)
  obtain ⟨l,h₂⟩ := flip_of_cubeAdjacent (cube (G.flip hyz))
  obtain ⟨p,hp⟩ := flip_of_cubeAdjacent (cube hvw)
  obtain ⟨q,h₃⟩ := flip_of_cubeAdjacent (cube (G.flip hyw))
  rw [hk] at h₂
  rw [hp] at h₃
  have kz : k = j := (two_step_neighbor hvy h₁ h₂).resolve_left (fun e => hxz (by rw [hk,e]))
  have pz : p = j := (two_step_neighbor hvy h₁ h₃).resolve_left (fun e => hxw (by rw [hp,e]))
  exact hzw (by rw [hk,hp,kz,pz])

end Graph
end RainbowSix
