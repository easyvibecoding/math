import Mathlib.Tactic

namespace RankFourDoubleBlocked

private abbrev BaseKey := Nat × Nat × Nat × Bool × Bool

private structure Seed where
  key : BaseKey
  slope : String
  intercept : String

private def extract (s : String) : List Nat :=
  s.toList.map fun c => if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private def inOrder (order : List Nat) (a b : Nat) : Bool := order.idxOf a < order.idxOf b

private def endLabel (n j : Nat) (s t : Bool) (v : Nat) (outgoing blue : Bool) : Nat :=
  if v = 0 then
    if outgoing != (blue && s) then n else 0
  else if v = j then
    if outgoing != (blue && t) then n + 1 else j
  else v

private def checks (seed : Seed) : Bool :=
  let (n,k,j,s,t) := seed.key
  let first := extract seed.slope
  let second := extract seed.intercept
  let all := List.range (n+2)
  let agree := fun a b => inOrder first a b == inOrder second a b
  let pair := fun blue stride v =>
    (endLabel n j s t v true blue, endLabel n j s t ((v+stride)%n) false blue)
  (first.length == n+2) && (second.length == n+2) &&
  all.all first.contains && all.all second.contains &&
  (([0,n].all fun a => [j,n+1].all fun b => inOrder first a b)) &&
  !agree 0 n && !agree j (n+1) &&
  ((List.range n).all fun v =>
    let (a,b) := pair false k v
    let (c,d) := pair true (3-k) v
    agree a b && !agree c d)

private def domain : List BaseKey := do
  let n ← [5,7,9,11]
  let k ← [1,2]
  let j ← (List.range (n-1)).map (· + 1)
  let s ← [false,true]
  let t ← [false,true]
  return (n,k,j,s,t)

private def seeds : List Seed :=
  [
    ⟨(5, 1, 1, false, false), "4205631", "5214306"⟩,
    ⟨(5, 1, 1, false, true), "4501623", "6243051"⟩,
    ⟨(5, 1, 1, true, false), "3045612", "5163204"⟩,
    ⟨(5, 1, 1, true, true), "4501623", "6240351"⟩,
    ⟨(5, 1, 2, false, false), "1350246", "0364125"⟩,
    ⟨(5, 1, 2, false, true), "1350246", "0341652"⟩,
    ⟨(5, 1, 2, true, false), "3045162", "5132064"⟩,
    ⟨(5, 1, 2, true, true), "3045162", "5132604"⟩,
    ⟨(5, 1, 3, false, false), "2503614", "6054213"⟩,
    ⟨(5, 1, 3, false, true), "0425631", "5230146"⟩,
    ⟨(5, 1, 3, true, false), "2503614", "6054213"⟩,
    ⟨(5, 1, 3, true, true), "0546132", "3512046"⟩,
    ⟨(5, 1, 4, false, false), "2056143", "4523016"⟩,
    ⟨(5, 1, 4, false, true), "1350264", "0341625"⟩,
    ⟨(5, 1, 4, true, false), "0354612", "5132064"⟩,
    ⟨(5, 1, 4, true, true), "0354612", "5132064"⟩,
    ⟨(5, 2, 1, false, false), "5420316", "0346152"⟩,
    ⟨(5, 2, 1, false, true), "5420316", "0346512"⟩,
    ⟨(5, 2, 1, true, false), "0561342", "1450263"⟩,
    ⟨(5, 2, 1, true, true), "4501623", "6053421"⟩,
    ⟨(5, 2, 2, false, false), "1405632", "5021346"⟩,
    ⟨(5, 2, 2, false, true), "0156342", "5261403"⟩,
    ⟨(5, 2, 2, true, false), "3045162", "5426310"⟩,
    ⟨(5, 2, 2, true, true), "3045162", "5423610"⟩,
    ⟨(5, 2, 3, false, false), "4250316", "0643125"⟩,
    ⟨(5, 2, 3, false, true), "4250316", "0634125"⟩,
    ⟨(5, 2, 3, true, false), "4105362", "5064213"⟩,
    ⟨(5, 2, 3, true, true), "4056312", "3542106"⟩,
    ⟨(5, 2, 4, false, false), "1302546", "2516430"⟩,
    ⟨(5, 2, 4, false, true), "1302546", "2516340"⟩,
    ⟨(5, 2, 4, true, false), "3054612", "6542310"⟩,
    ⟨(5, 2, 4, true, true), "0516342", "4521036"⟩,
    ⟨(7, 1, 1, false, false), "357018642", "805324671"⟩,
    ⟨(7, 1, 1, false, true), "350624781", "705134286"⟩,
    ⟨(7, 1, 1, true, false), "507834612", "375182064"⟩,
    ⟨(7, 1, 1, true, true), "350624781", "751342086"⟩,
    ⟨(7, 1, 2, false, false), "607452183", "843271650"⟩,
    ⟨(7, 1, 2, false, true), "071528346", "873506142"⟩,
    ⟨(7, 1, 2, true, false), "350674182", "751320846"⟩,
    ⟨(7, 1, 2, true, true), "350674182", "751324806"⟩,
    ⟨(7, 1, 3, false, false), "271603485", "465072831"⟩,
    ⟨(7, 1, 3, false, true), "170238546", "506814273"⟩,
    ⟨(7, 1, 3, true, false), "720143685", "064257831"⟩,
    ⟨(7, 1, 3, true, true), "057462813", "237501648"⟩,
    ⟨(7, 1, 4, false, false), "517034682", "305861247"⟩,
    ⟨(7, 1, 4, false, true), "517034682", "305612847"⟩,
    ⟨(7, 1, 4, true, false), "375120486", "057613842"⟩,
    ⟨(7, 1, 4, true, true), "375120486", "057613824"⟩,
    ⟨(7, 1, 5, false, false), "602743815", "457216803"⟩,
    ⟨(7, 1, 5, false, true), "076281543", "542703168"⟩,
    ⟨(7, 1, 5, true, false), "407251863", "872064351"⟩,
    ⟨(7, 1, 5, true, true), "076281543", "574203168"⟩,
    ⟨(7, 1, 6, false, false), "517034862", "305681247"⟩,
    ⟨(7, 1, 6, false, true), "317086542", "615032487"⟩,
    ⟨(7, 1, 6, true, false), "247106385", "086425731"⟩,
    ⟨(7, 1, 6, true, true), "247106385", "084265731"⟩,
    ⟨(7, 2, 1, false, false), "507834612", "465170283"⟩,
    ⟨(7, 2, 1, false, true), "350624781", "612435870"⟩,
    ⟨(7, 2, 1, true, false), "507834612", "467251083"⟩,
    ⟨(7, 2, 1, true, true), "507834612", "467218503"⟩,
    ⟨(7, 2, 2, false, false), "702534861", "460583172"⟩,
    ⟨(7, 2, 2, false, true), "702534861", "460531872"⟩,
    ⟨(7, 2, 2, true, false), "350674182", "764283510"⟩,
    ⟨(7, 2, 2, true, true), "350674182", "764235810"⟩,
    ⟨(7, 2, 3, false, false), "276401583", "056132784"⟩,
    ⟨(7, 2, 3, false, true), "760432581", "056834172"⟩,
    ⟨(7, 2, 3, true, false), "250786314", "361245870"⟩,
    ⟨(7, 2, 3, true, true), "704216538", "105834672"⟩,
    ⟨(7, 2, 4, false, false), "501632784", "247168503"⟩,
    ⟨(7, 2, 4, false, true), "501632784", "247165083"⟩,
    ⟨(7, 2, 4, true, false), "502176483", "168532470"⟩,
    ⟨(7, 2, 4, true, true), "507614328", "678452103"⟩,
    ⟨(7, 2, 5, false, false), "708462315", "354608172"⟩,
    ⟨(7, 2, 5, false, true), "708462315", "345608172"⟩,
    ⟨(7, 2, 5, true, false), "708462315", "354610728"⟩,
    ⟨(7, 2, 5, true, true), "708462315", "345610728"⟩,
    ⟨(7, 2, 6, false, false), "247106385", "180327546"⟩,
    ⟨(7, 2, 6, false, true), "317086542", "607423518"⟩,
    ⟨(7, 2, 6, true, false), "247106385", "018327546"⟩,
    ⟨(7, 2, 6, true, true), "247106385", "013258467"⟩,
    ⟨(9, 1, 1, false, false), "2480367591a", "9642a185703"⟩,
    ⟨(9, 1, 1, false, true), "0579183246a", "37564290a81"⟩,
    ⟨(9, 1, 1, true, false), "053794a2816", "971a3562408"⟩,
    ⟨(9, 1, 1, true, true), "0579183246a", "39756420a81"⟩,
    ⟨(9, 1, 2, false, false), "1935708a246", "0753681294a"⟩,
    ⟨(9, 1, 2, false, true), "1935708a246", "075368142a9"⟩,
    ⟨(9, 1, 2, true, false), "0798351a642", "5971346208a"⟩,
    ⟨(9, 1, 2, true, true), "961028457a3", "a0846793512"⟩,
    ⟨(9, 1, 3, false, false), "290571386a4", "a7095468231"⟩,
    ⟨(9, 1, 3, false, true), "2480967531a", "64a92351870"⟩,
    ⟨(9, 1, 3, true, false), "290571386a4", "a7546023981"⟩,
    ⟨(9, 1, 3, true, true), "0798351264a", "54a39761208"⟩,
    ⟨(9, 1, 4, false, false), "7356190a428", "05781324a69"⟩,
    ⟨(9, 1, 4, false, true), "19806532a74", "34681705a29"⟩,
    ⟨(9, 1, 4, true, false), "5097638124a", "79135a42086"⟩,
    ⟨(9, 1, 4, true, true), "19806532a74", "3468175a209"⟩,
    ⟨(9, 1, 5, false, false), "8206791435a", "46a59231870"⟩,
    ⟨(9, 1, 5, false, true), "8206791435a", "46a59231870"⟩,
    ⟨(9, 1, 5, true, false), "8026194357a", "46a52318790"⟩,
    ⟨(9, 1, 5, true, true), "1893204675a", "680a3142579"⟩,
    ⟨(9, 1, 6, false, false), "5319204678a", "70a81356429"⟩,
    ⟨(9, 1, 6, false, true), "87301925a46", "5618342907a"⟩,
    ⟨(9, 1, 6, true, false), "5319204678a", "7a081356429"⟩,
    ⟨(9, 1, 6, true, true), "87301925a46", "561834297a0"⟩,
    ⟨(9, 1, 7, false, false), "96405237a18", "a0824679135"⟩,
    ⟨(9, 1, 7, false, true), "24803695a17", "96421870a53"⟩,
    ⟨(9, 1, 7, true, false), "96405237a18", "a2409813675"⟩,
    ⟨(9, 1, 7, true, true), "96405237a18", "a2408679135"⟩,
    ⟨(9, 1, 8, false, false), "735461290a8", "05786a13924"⟩,
    ⟨(9, 1, 8, false, true), "735461290a8", "05781392a64"⟩,
    ⟨(9, 1, 8, true, false), "09a78135624", "5793146820a"⟩,
    ⟨(9, 1, 8, true, true), "2490367581a", "0a642579183"⟩,
    ⟨(9, 2, 1, false, false), "98046237a51", "307819a5462"⟩,
    ⟨(9, 2, 1, false, true), "98046237a51", "30781a95462"⟩,
    ⟨(9, 2, 1, true, false), "053794a2816", "8910465723a"⟩,
    ⟨(9, 2, 1, true, true), "053794a2816", "89146523a07"⟩,
    ⟨(9, 2, 2, false, false), "39502a47168", "a4316580927"⟩,
    ⟨(9, 2, 2, false, true), "09a57138624", "192a8064573"⟩,
    ⟨(9, 2, 2, true, false), "7398560421a", "8674a351092"⟩,
    ⟨(9, 2, 2, true, true), "09a57138624", "18902a64573"⟩,
    ⟨(9, 2, 3, false, false), "572089a4163", "81324657a90"⟩,
    ⟨(9, 2, 3, false, true), "468950a3721", "3054768192a"⟩,
    ⟨(9, 2, 3, true, false), "69814037a52", "a0756894213"⟩,
    ⟨(9, 2, 3, true, true), "216845903a7", "01576a29834"⟩,
    ⟨(9, 2, 4, false, false), "570924136a8", "6a519870324"⟩,
    ⟨(9, 2, 4, false, true), "980a6237154", "307819245a6"⟩,
    ⟨(9, 2, 4, true, false), "570924136a8", "6a518970324"⟩,
    ⟨(9, 2, 4, true, true), "5097638124a", "6892a453107"⟩,
    ⟨(9, 2, 5, false, false), "247039a1568", "35124687a90"⟩,
    ⟨(9, 2, 5, false, true), "24893670a15", "70835a12469"⟩,
    ⟨(9, 2, 5, true, false), "247039a1568", "3512468970a"⟩,
    ⟨(9, 2, 5, true, true), "6249870153a", "7a568103249"⟩,
    ⟨(9, 2, 6, false, false), "9274306a185", "a3187092546"⟩,
    ⟨(9, 2, 6, false, true), "9804623715a", "307819a5462"⟩,
    ⟨(9, 2, 6, true, false), "9274306a185", "a3187092546"⟩,
    ⟨(9, 2, 6, true, true), "987103a5462", "4678092135a"⟩,
    ⟨(9, 2, 7, false, false), "492650a1783", "1573468092a"⟩,
    ⟨(9, 2, 7, false, true), "9218074653a", "0a751983246"⟩,
    ⟨(9, 2, 7, true, false), "492650a1783", "1057346892a"⟩,
    ⟨(9, 2, 7, true, true), "96405237a18", "5310a689742"⟩,
    ⟨(9, 2, 8, false, false), "0984623715a", "319a0785462"⟩,
    ⟨(9, 2, 8, false, true), "0984623715a", "319a8075462"⟩,
    ⟨(9, 2, 8, true, false), "0984623715a", "31a90785462"⟩,
    ⟨(9, 2, 8, true, true), "0984623715a", "31a89075462"⟩,
    ⟨(11, 1, 1, false, false), "4286a35097bc1", "b21ac68790453"⟩,
    ⟨(11, 1, 1, false, true), "4286a35097bc1", "b21ca68790453"⟩,
    ⟨(11, 1, 1, true, false), "4286a35097bc1", "b1a02c6879453"⟩,
    ⟨(11, 1, 1, true, true), "597830a2bc614", "b137954620ca8"⟩,
    ⟨(11, 1, 2, false, false), "b07539486c21a", "290ba135768c4"⟩,
    ⟨(11, 1, 2, false, true), "b907c3548a621", "2c57609b1a834"⟩,
    ⟨(11, 1, 2, true, false), "b07539486c21a", "209ba135768c4"⟩,
    ⟨(11, 1, 2, true, true), "b907c3548a621", "2c0579b1a3684"⟩,
    ⟨(11, 1, 3, false, false), "64a518079bc32", "3124cb8a90675"⟩,
    ⟨(11, 1, 3, false, true), "4286a05b97c31", "b231a6879045c"⟩,
    ⟨(11, 1, 3, true, false), "64a518079bc32", "3124cb8a09675"⟩,
    ⟨(11, 1, 3, true, true), "2b901357ca486", "c795684023ba1"⟩,
    ⟨(11, 1, 4, false, false), "0b572c19843a6", "42b390a17568c"⟩,
    ⟨(11, 1, 4, false, true), "b92703548a6c1", "576c209b1a834"⟩,
    ⟨(11, 1, 4, true, false), "0b572c19843a6", "4239b0a17568c"⟩,
    ⟨(11, 1, 4, true, true), "b92703548a6c1", "5796c02b1a834"⟩,
    ⟨(11, 1, 5, false, false), "a867402b13c59", "b2468531a90c7"⟩,
    ⟨(11, 1, 5, false, true), "a867402b13c59", "b24685c31a907"⟩,
    ⟨(11, 1, 5, true, false), "b2460c3185a97", "0a8642579b13c"⟩,
    ⟨(11, 1, 5, true, true), "b2460c3185a97", "0a864279b135c"⟩,
    ⟨(11, 1, 6, false, false), "719b08a3546c2", "53097c6a124b8"⟩,
    ⟨(11, 1, 6, false, true), "4059b768c2a13", "2b790c4351a86"⟩,
    ⟨(11, 1, 6, true, false), "02a89b4c17635", "64253c87b01a9"⟩,
    ⟨(11, 1, 6, true, true), "4059b768c2a13", "27c435b901a86"⟩,
    ⟨(11, 1, 7, false, false), "a8604b2713c59", "246853b1a90c7"⟩,
    ⟨(11, 1, 7, false, true), "a8604b2713c59", "24685c3b1a907"⟩,
    ⟨(11, 1, 7, true, false), "2481b3a0c6975", "6457a89c0231b"⟩,
    ⟨(11, 1, 7, true, true), "2481b3a0c6975", "6457a89c0231b"⟩,
    ⟨(11, 1, 8, false, false), "6b09ac2485371", "846790c2b1a35"⟩,
    ⟨(11, 1, 8, false, true), "b2465071398ac", "90ac642b31758"⟩,
    ⟨(11, 1, 8, true, false), "6b09ac2485371", "84679c20b1a35"⟩,
    ⟨(11, 1, 8, true, true), "b2465071398ac", "9c6470235ba18"⟩,
    ⟨(11, 1, 9, false, false), "a867402b13c59", "b246895731ac0"⟩,
    ⟨(11, 1, 9, false, true), "a867402b13c59", "b24689531a0c7"⟩,
    ⟨(11, 1, 9, true, false), "b2465871309ac", "0a86423cb1975"⟩,
    ⟨(11, 1, 9, true, true), "a867402b13c59", "24689b531a0c7"⟩,
    ⟨(11, 1, 10, false, false), "0b4ca68521973", "2b8a6431790c5"⟩,
    ⟨(11, 1, 10, false, true), "0b4ca68521973", "2b86431a790c5"⟩,
    ⟨(11, 1, 10, true, false), "0b4ca68521973", "28a64379b01c5"⟩,
    ⟨(11, 1, 10, true, true), "6b890a24c5371", "420c8679b1a35"⟩,
    ⟨(11, 2, 1, false, false), "b2a8964017c35", "c390a1b278564"⟩,
    ⟨(11, 2, 1, false, true), "b2a8964017c35", "c390a1b278564"⟩,
    ⟨(11, 2, 1, true, false), "b2a8964017c35", "c39a10b278564"⟩,
    ⟨(11, 2, 1, true, true), "b2a8964017c35", "c39a10b278564"⟩,
    ⟨(11, 2, 2, false, false), "53746908ba2c1", "46587a9c31b02"⟩,
    ⟨(11, 2, 2, false, true), "190534bac7826", "b24c1a8906573"⟩,
    ⟨(11, 2, 2, true, false), "53746908ba2c1", "46587ab9c3120"⟩,
    ⟨(11, 2, 2, true, true), "3715094ab862c", "b04c231a86795"⟩,
    ⟨(11, 2, 3, false, false), "a8674b2013c59", "c079a1b385642"⟩,
    ⟨(11, 2, 3, false, true), "a8674b2013c59", "c079a1b385642"⟩,
    ⟨(11, 2, 3, true, false), "b9270c548a631", "38a910b24c675"⟩,
    ⟨(11, 2, 3, true, true), "b9270c548a631", "3c8a910b24675"⟩,
    ⟨(11, 2, 4, false, false), "b9702a5648c31", "6ca8907531b24"⟩,
    ⟨(11, 2, 4, false, true), "b92703548a6c1", "8a9067c31b245"⟩,
    ⟨(11, 2, 4, true, false), "103a82b6c5479", "24b013579a86c"⟩,
    ⟨(11, 2, 4, true, true), "6ba518079c432", "457609ab213c8"⟩,
    ⟨(11, 2, 5, false, false), "4286a3b0975c1", "0978ac354612b"⟩,
    ⟨(11, 2, 5, false, true), "4286a3b0975c1", "0978ac345612b"⟩,
    ⟨(11, 2, 5, true, false), "04b72c19853a6", "581ab034679c2"⟩,
    ⟨(11, 2, 5, true, true), "097b2ac658431", "563ab1240897c"⟩,
    ⟨(11, 2, 6, false, false), "92b41706ca583", "c1a890753246b"⟩,
    ⟨(11, 2, 6, false, true), "4059b768c2a13", "8a1b09c534672"⟩,
    ⟨(11, 2, 6, true, false), "4b09675213a8c", "10ab89c753462"⟩,
    ⟨(11, 2, 6, true, true), "4059b768c2a13", "8ab109c534672"⟩,
    ⟨(11, 2, 7, false, false), "4286a35b90c71", "903547c8a12b6"⟩,
    ⟨(11, 2, 7, false, true), "4286a35b90c71", "9035478a12bc6"⟩,
    ⟨(11, 2, 7, true, false), "b2a8964017c35", "9a10b32c87564"⟩,
    ⟨(11, 2, 7, true, true), "b2a8964017c35", "9a10b32c78564"⟩,
    ⟨(11, 2, 8, false, false), "5a713b024c698", "0b2465879a13c"⟩,
    ⟨(11, 2, 8, false, true), "b2465071398ac", "1a0bc57324689"⟩,
    ⟨(11, 2, 8, true, false), "5a713b024c698", "0b2465879a13c"⟩,
    ⟨(11, 2, 8, true, true), "b2465071398ac", "10abc57324689"⟩,
    ⟨(11, 2, 9, false, false), "824b160735ca9", "7981a0c32b546"⟩,
    ⟨(11, 2, 9, false, true), "b049a68521c73", "5a0c971b34682"⟩,
    ⟨(11, 2, 9, true, false), "824b160735ca9", "79801ac32b546"⟩,
    ⟨(11, 2, 9, true, true), "b049a68521c73", "5a10bc9734682"⟩,
    ⟨(11, 2, 10, false, false), "b867402a13c59", "1c0b3798a5642"⟩,
    ⟨(11, 2, 10, false, true), "6b890a24c5371", "53c9768a01b24"⟩,
    ⟨(11, 2, 10, true, false), "b867402a13c59", "10cb3798a5642"⟩,
    ⟨(11, 2, 10, true, true), "b867402a13c59", "10379c8ab5642"⟩
  ]

section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

/-- All quotient sizes, relative vertices, color steps and endpoint switches occur. -/
theorem complete : seeds.map Seed.key = domain := by
  decide

/-- All 224 covered cases have two compatible orders and the two required blocks. -/
theorem checked : seeds.all checks = true := by
  decide


private def residualCase (bluePath slope intercept : String) : Bool :=
  let letters := fun s : String => s.toList.map fun v => v.toNat - 'B'.toNat
  let blue := letters bluePath
  let first := letters slope
  let second := letters intercept
  let all := List.range 12
  let permutation := fun order : List Nat => order.length == 12 && all.all order.contains
  let a := blue.headD 12
  let b := blue.getLastD 12
  let agree := fun u v => inOrder first u v == inOrder second u v
  let steps := blue.zip blue.tail
  let switched := fun i j => (i == a && j == b) || (i == b && j == a)
  permutation blue && permutation first && permutation second &&
  ((List.range 11).any fun i => switched i (i+1)) &&
  (steps.any fun (u,v) => (u==0 && v==11) || (u==11 && v==0)) &&
  ([a,b].all fun v => [0,11].all fun w => inOrder first v w) &&
  ((List.range 11).all fun i => switched i (i+1) || agree i (i+1)) &&
  (steps.all fun (u,v) => !agree u v) && !agree a b

/-- The four residual pairs pass after the protected edge is returned to blue. -/
theorem switchedResiduals :
    residualCase "GDFCEBMJLIKH" "FGHDIEKCJLMB" "KHLIDCFGBMJE" = true ∧
    residualCase "GDFCEBMKILJH" "GIKFHDECJMLB" "DCBMKLIJHGFE" = true ∧
    residualCase "GECFDBMJLIKH" "JCIHGLMEKDBF" "EGFCBDLMJKIH" = true ∧
    residualCase "GECFDBMKILJH" "HLGMCBEDFJKI" "JEGHILKFCDBM" = true := by
  decide

end

end RankFourDoubleBlocked
