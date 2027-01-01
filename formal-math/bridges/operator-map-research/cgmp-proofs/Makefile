CC = gcc
CFLAGS = -std=c11 -O2 -Wall -Wextra -Werror
LDFLAGS = -lgmp

all: check_modular check_certs

check_modular: check_modular.o poly.o
	$(CC) $(CFLAGS) -o $@ check_modular.o poly.o $(LDFLAGS)

check_certs: check_certs.o ore.o poly.o seeds.o steps.o
	$(CC) $(CFLAGS) -o $@ check_certs.o ore.o poly.o seeds.o steps.o $(LDFLAGS)

check_modular.o: check_modular.c poly.h
	$(CC) $(CFLAGS) -c check_modular.c

check_certs.o: check_certs.c ore.h poly.h seeds.h steps.h
	$(CC) $(CFLAGS) -c check_certs.c

ore.o: ore.c ore.h poly.h
	$(CC) $(CFLAGS) -c ore.c

poly.o: poly.c poly.h
	$(CC) $(CFLAGS) -c poly.c

seeds.o: seeds.c seeds.h ore.h poly.h
	$(CC) $(CFLAGS) -c seeds.c

steps.o: steps.c steps.h ore.h poly.h
	$(CC) $(CFLAGS) -c steps.c

clean:
	rm -f *.o check_modular check_certs

.PHONY: all clean
