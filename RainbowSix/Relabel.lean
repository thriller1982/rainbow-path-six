import RainbowSix.Graph

namespace RainbowSix
namespace Graph

variable {V : Type}

/-- Renaming colors does not change the graph or its notion of a simple path. -/
def recolor (G : Graph V) (f : Nat → Nat) : Graph V where
  vertices := G.vertices
  nodup_vertices := G.nodup_vertices
  adj := G.adj
  symm := G.symm
  loopless := G.loopless
  ends := G.ends
  color := fun a b => f (G.color a b)
  color_symm := fun a b => congrArg f (G.color_symm a b)

theorem walk_recolor (G : Graph V) (f : Nat → Nat) (p : List V) :
    (G.recolor f).walk p ↔ G.walk p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      change (G.adj a b = true ∧ (G.recolor f).walk (b::t)) ↔
        (G.adj a b = true ∧ G.walk (b::t))
      rw [ih]

theorem pathColors_recolor (G : Graph V) (f : Nat → Nat) :
    ∀ p : List V, (G.recolor f).pathColors p = (G.pathColors p).map f
  | [] => rfl
  | [_] => rfl
  | a::b::t => by
    change f (G.color a b) :: (G.recolor f).pathColors (b::t) =
      f (G.color a b) :: (G.pathColors (b::t)).map f
    rw [pathColors_recolor G f (b::t)]

theorem proper_recolor (G : Graph V) (f : Nat → Nat)
    (injective : ∀ {i j}, f i = f j → i=j) (hp : G.Proper) :
    (G.recolor f).Proper :=
  fun hx hy he => hp hx hy (injective he)

theorem nodup_map_iff_of_inj {A B : Type} (f : A → B)
    (injective : ∀ {i j}, f i = f j → i=j) (l : List A) :
    (l.map f).Nodup ↔ l.Nodup := by
  change (l.map f).Pairwise (· ≠ ·) ↔ l.Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  exact ⟨fun h => h.imp (fun ne eq => ne (congrArg f eq)),
    fun h => h.imp (fun ne eq => ne (injective eq))⟩

theorem hasSix_recolor_iff (G : Graph V) (f : Nat → Nat)
    (injective : ∀ {i j}, f i = f j → i=j) :
    (G.recolor f).HasSix ↔ G.HasSix := by
  constructor
  · rintro ⟨p,hp,hn,hw,hc⟩
    rw [pathColors_recolor] at hc
    exact ⟨p,hp,hn,(walk_recolor G f p).mp hw,
      (nodup_map_iff_of_inj f injective _).mp hc⟩
  · rintro ⟨p,hp,hn,hw,hc⟩
    refine ⟨p,hp,hn,(walk_recolor G f p).mpr hw,?_⟩
    rw [pathColors_recolor]
    exact (nodup_map_iff_of_inj f injective _).mpr hc

def edgeColors (G : Graph V) : List Nat :=
  G.vertices.flatMap (fun x => (G.neighbors x).map (G.color x))

def colorBound (G : Graph V) : Nat := G.edgeColors.foldr max 0

private theorem le_list_max {c : Nat} {s : List Nat} (h : c ∈ s) :
    c ≤ s.foldr max 0 := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rcases List.mem_cons.mp h with h|h
    · subst c; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem edge_color_le_bound (G : Graph V) {x y : V} (h : G.adj x y = true) :
    G.color x y ≤ G.colorBound := by
  apply le_list_max
  exact List.mem_flatMap.mpr ⟨x,(G.ends h).1,List.mem_map.mpr ⟨y,G.mem_neighbors.mpr h,rfl⟩⟩

end Graph

/-- Renames colors so that one distinguished color is first and an incident
palette is last among bounded colors. The unbounded case keeps global injectivity. -/
def orderColor (bound first : Nat) (last : List Nat) (c : Nat) : Nat :=
  if c = first then 0 else
  if bound < c then 2*bound+3+c else
  if c ∈ last then bound+2+c else c+1

theorem orderColor_injective (bound first : Nat) (last : List Nat) {a b : Nat}
    (eq : orderColor bound first last a = orderColor bound first last b) :
    a = b := by
  unfold orderColor at eq
  split at eq <;> split at eq <;> (try omega)
  all_goals (repeat' first | (split at eq) | contradiction) <;> omega

theorem orderColor_first (bound first : Nat) (last : List Nat) :
    orderColor bound first last first = 0 := by simp [orderColor]

theorem orderColor_first_lt (bound first : Nat) (last : List Nat) {c : Nat}
    (h : c ≠ first) : orderColor bound first last first < orderColor bound first last c := by
  rw [orderColor_first]
  simp only [orderColor,if_neg h]
  split <;> (try split) <;> omega

theorem orderColor_palette_last (bound first : Nat) (last : List Nat) {x y : Nat}
    (hx : x ≤ bound) (hy : y ≤ bound) (mx : x ∉ last) (my : y ∈ last)
    (ny : y ≠ first) : orderColor bound first last x < orderColor bound first last y := by
  simp only [orderColor,if_neg ny, if_neg (Nat.not_lt.mpr hy), if_pos my]
  by_cases nx : x = first
  · simp [nx]; omega
  · simp only [if_neg nx,if_neg (Nat.not_lt.mpr hx),if_neg mx]
    omega

end RainbowSix
