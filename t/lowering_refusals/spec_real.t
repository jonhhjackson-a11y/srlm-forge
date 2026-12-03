t 1
task tf(n: int) returns (q: real)
  ensures q == sf(n)
spec fun sf(k: int): real = 1.5
{
  q := sf(n);
}
