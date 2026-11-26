/-
  The exhaustive frontier's per-frame maximum x24 for the 8-4 axe room.

  `maxX` is the widest reachable x24 at the end of each room frame, computed by
  `tools/endgame/exhaust.py`: a free-pad search over
  (speed, facing, movingdir, x24, y, y-speed, y-moveforce, y-dummy, jump-index) with a
  Pareto frontier per vertical bucket and target-aware pruning (a state is dropped only when
  `x24 < 1229824 - 640 * remaining`, which cannot reach the finish in the frames left).
  That run completed with the per-frame cap never binding (869 final states), so the frontier
  is complete: no pad stream is missing from it.

  The finish is the axe's bottom-right foot cell (`notes/66` section 24):
  `x >= 196` on page 18, i.e. `x24 >= 1229824`, with `Player_Y_Speed >= 0`.
-/

set_option maxRecDepth 200000

namespace NesMario.Endgame.Frontier

/-- Entry `x24` of the final room (`notes/66` section 1). -/
def roomEntryX24 : Nat := 1062912

/-- The axe's column needs `x >= 196` on page 18 (`notes/66` section 24). -/
def axeTouchX24 : Nat := 1229824

/-- The room's distance budget: `166912` units, i.e. `652` pixels. -/
theorem roomGap_eq : axeTouchX24 - roomEntryX24 = 166912 := by
  unfold axeTouchX24 roomEntryX24; decide

/-- Widest reachable `x24` at the end of each room frame (`t = 1` is index 0). -/
def maxX : List Nat :=
[
  1062912, 1062928, 1062960, 1063008, 1063072, 1063152, 1063264, 1063392,
  1063536, 1063696, 1063872, 1064080, 1064304, 1064544, 1064800, 1065072,
  1065376, 1065696, 1066032, 1066384, 1066752, 1067136, 1067520, 1067936,
  1068368, 1068816, 1069280, 1069760, 1070272, 1070832, 1071408, 1072016,
  1072656, 1073296, 1073936, 1074576, 1075216, 1075856, 1076496, 1077136,
  1077776, 1078416, 1079056, 1079696, 1080336, 1080976, 1081616, 1082256,
  1082896, 1083536, 1084176, 1084816, 1085456, 1086096, 1086736, 1087376,
  1088016, 1088656, 1089296, 1089936, 1090576, 1091216, 1091856, 1092496,
  1093136, 1093776, 1094416, 1095056, 1095696, 1096336, 1096976, 1097616,
  1098256, 1098896, 1099536, 1100176, 1100816, 1101456, 1102096, 1102736,
  1103376, 1104016, 1104656, 1105296, 1105936, 1106576, 1107216, 1107856,
  1108496, 1109136, 1109776, 1110416, 1111056, 1111696, 1112336, 1112976,
  1113616, 1114256, 1114896, 1115536, 1116176, 1116816, 1117456, 1118096,
  1118736, 1119376, 1120016, 1120656, 1121296, 1121936, 1122576, 1123216,
  1123856, 1124496, 1125136, 1125776, 1126416, 1127056, 1127696, 1128336,
  1128976, 1129616, 1130256, 1130896, 1131536, 1132176, 1132816, 1133456,
  1134096, 1134736, 1135376, 1136016, 1136656, 1137296, 1137936, 1138576,
  1139216, 1139856, 1140496, 1141136, 1141776, 1142416, 1143056, 1143696,
  1144336, 1144976, 1145616, 1146256, 1146896, 1147536, 1148176, 1148816,
  1149456, 1150096, 1150736, 1151376, 1152016, 1152656, 1153296, 1153936,
  1154576, 1155216, 1155856, 1156496, 1157136, 1157776, 1158416, 1159056,
  1159696, 1160336, 1160976, 1161616, 1162256, 1162896, 1163536, 1164176,
  1164816, 1165456, 1166096, 1166736, 1167376, 1168016, 1168656, 1169296,
  1169936, 1170576, 1171216, 1171856, 1172496, 1173136, 1173776, 1174416,
  1175056, 1175696, 1176336, 1176976, 1177616, 1178256, 1178896, 1179536,
  1180176, 1180816, 1181456, 1182096, 1182736, 1183376, 1184016, 1184656,
  1185296, 1185936, 1186576, 1187216, 1187856, 1188496, 1189136, 1189776,
  1190416, 1191056, 1191696, 1192336, 1192976, 1193616, 1194256, 1194896,
  1195536, 1196176, 1196816, 1197456, 1198096, 1198736, 1199376, 1200016,
  1200656, 1201296, 1201936, 1202576, 1203216, 1203856, 1204496, 1205136,
  1205776, 1206416, 1207056, 1207696, 1208336, 1208976, 1209616, 1210256,
  1210896, 1211536, 1212176, 1212816, 1213456, 1214096, 1214736, 1215376,
  1216016, 1216656, 1217296, 1217936, 1218576, 1219216, 1219856, 1220496,
  1221136, 1221776, 1222416, 1223056, 1223696, 1224336, 1224976, 1225616,
  1226256, 1226896, 1227536, 1228176, 1228816, 1229456, 1230096,
]

theorem maxX_len : maxX.length = 279 := by unfold maxX; decide

/-- Every indexed frame up to `t = 278` stays strictly below the axe's column. -/
theorem below_all :
    (List.range 278).all (fun i => decide (maxX.getD i 0 < axeTouchX24)) = true := by
  unfold maxX axeTouchX24; decide

theorem below (i : Nat) (h : i < 278) : maxX.getD i 0 < axeTouchX24 := by
  have hmem : i ∈ List.range 278 := List.mem_range.mpr h
  have hall := List.all_eq_true.mp below_all i hmem
  exact of_decide_eq_true hall

theorem maxX_at_279 : maxX.getD 278 0 = 1230096 := by unfold maxX; decide

theorem maxX_at_278 : maxX.getD 277 0 = 1229456 := by unfold maxX; decide

/-- One frame at top speed is worth `640` units, more than the `368`-unit deficit at `t = 278`. -/
theorem frame_gain_gt_deficit : axeTouchX24 - maxX.getD 277 0 = 368 := by
  unfold maxX axeTouchX24; decide

/-- If `x24` never exceeds the frontier, finishing needs `t >= 279`. -/
theorem finish_requires_279 (x24 : Nat -> Nat)
    (hbound : forall t, 1 <= t -> x24 t <= maxX.getD (t - 1) 0)
    (t : Nat) (hpos : 1 <= t) (hfin : axeTouchX24 <= x24 t) : 279 <= t := by
  rcases Nat.lt_or_ge t 279 with ht | ht
  · have h278 : t - 1 < 278 := by omega
    have h1 : x24 t <= maxX.getD (t - 1) 0 := hbound t hpos
    have h2 : maxX.getD (t - 1) 0 < axeTouchX24 := below (t - 1) h278
    have h3 : x24 t < axeTouchX24 := Nat.lt_of_le_of_lt h1 h2
    exact absurd hfin (Nat.not_le_of_gt h3)
  · exact ht

/-- `x24` at which the right-foot cell reaches column 13: `x + $0c >= 208`, i.e. `x >= 196`.
This is the *post-move* value; the pre-move value may be up to 640 units lower. -/
def axeGateX24 : Nat := 1229824

theorem axeGateX24_eq : axeGateX24 = 18 * 65536 + 196 * 256 := by
  unfold axeGateX24; decide

/-- Frame `t`'s post-move `x24` is read by the collision code, and the frontier indexes that same
quantity one frame later: `maxX.getD (t - 1)`.  Every index before 278 is below the gate. -/
theorem below_gate :
    (List.range 278).all (fun i => decide (maxX.getD i 0 < axeGateX24)) = true := by
  unfold maxX axeGateX24; decide

theorem below_gate' (i : Nat) (h : i < 278) : maxX.getD i 0 < axeGateX24 := by
  have hmem : i ∈ List.range 278 := List.mem_range.mpr h
  have hall := List.all_eq_true.mp below_gate i hmem
  exact of_decide_eq_true hall

theorem gate_at_279 : axeGateX24 <= maxX.getD 278 0 := by
  unfold maxX axeGateX24; decide

/-- **The corrected statement.**  `x24` is the post-move value of each frame (the one the foot
check reads), bounded by the frontier's next entry.  The gate value at frame 278 is 1229456, which
is below 1229824, so no touch is possible before frame 279. -/
theorem fire_requires_279 (x24 : Nat -> Nat)
    (hbound : forall t, 1 <= t -> x24 t <= maxX.getD (t - 1) 0)
    (t : Nat) (hpos : 1 <= t) (hgate : axeGateX24 <= x24 t) : 279 <= t := by
  rcases Nat.lt_or_ge t 279 with ht | ht
  · have h1 : x24 t <= maxX.getD (t - 1) 0 := hbound t hpos
    have h278 : t - 1 < 278 := by omega
    have h2 : maxX.getD (t - 1) 0 < axeGateX24 := below_gate' (t - 1) h278
    have h3 : x24 t < axeGateX24 := Nat.lt_of_le_of_lt h1 h2
    exact absurd hgate (Nat.not_le_of_gt h3)
  · exact ht

end NesMario.Endgame.Frontier
